/*
    NitroHax -- Cheat tool for the Nintendo DS
    Copyright (C) 2008  Michael "Chishm" Chisholm

    This program is free software: you can redistribute it and/or modify
    it under the terms of the GNU General Public License as published by
    the Free Software Foundation, either version 3 of the License, or
    (at your option) any later version.

    This program is distributed in the hope that it will be useful,
    but WITHOUT ANY WARRANTY; without even the implied warranty of
    MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
    GNU General Public License for more details.

    You should have received a copy of the GNU General Public License
    along with this program.  If not, see <http://www.gnu.org/licenses/>.
*/

#include "read_card.h"

#include <nds.h>
#include <nds/arm9/cache.h>
#include <nds/dma.h>
#include <nds/card.h>
#include <string.h>

#include "tonccpy.h"
#include "encryption.h"
#include "common.h"

typedef union
{
	char title[4];
	u32 key;
} GameCode;

bool cardUnencrypted = false;
static bool normalChip = false;	// As defined by GBAtek, normal chip secure area is accessed in blocks of 0x200, other chip in blocks of 0x1000
static u32 portFlags = 0;
static u32 headerData[CARD_NDS_HEADER_SIZE/sizeof(u32)] = {0};
static u32 secureArea[(CARD_EARLY_MAX - CARD_SECURE_AREA_OFFSET)/sizeof(u32)];
static bool skipDelay = false;		// some flashcarts were only made to work without the secure area delay
static bool noGapClock = false;		// no clock pulses in the gaps of KEY1 commands, also for the older chip type
static u32 secureEnd = CARD_DATA_OFFSET;	// secureArea has the card up to here. Normally only the secure area
static bool keepSecure = false;	// secureArea is right, so dont change it any more
static u32 readBuffer[0x2000/sizeof(u32)];
static u32 firstBlock[CARD_DATA_BLOCK_SIZE/sizeof(u32)];	// was read to see if the card works, see openCard
static u32 firstBlockSrc = 0;
static bool canRestart = false;
static bool slowRead = false;
static u16 readDelay = 0;		// after each read, in units of 7.6 microseconds
bool cardUnreliable = false;

static const u8 cardSeedBytes[] = {0xE8, 0x4D, 0x5A, 0xB1, 0x17, 0x8F, 0x99, 0xD5};

static u32 randomSeed = 0;
static u32 getRandomNumber(void) {
	if (!randomSeed) return 4;	// chosen by fair dice roll.
	randomSeed = randomSeed * 1664525 + 1013904223;
	return randomSeed >> 8;
}

void decryptSecureArea (u32 gameCode, u32* secureArea, int iCardDevice)
{
	init_keycode (gameCode, 2, 8, iCardDevice);
	crypt_64bit_down (secureArea);

	init_keycode (gameCode, 3, 8, iCardDevice);

	for (int i = 0; i < 0x200; i+= 2) {
		crypt_64bit_down (secureArea + i);
	}
}

static struct {
	unsigned int iii;
	unsigned int jjj;
	unsigned int kkkkk;
	unsigned int llll;
	unsigned int mmm;
	unsigned int nnn;
} key1data;


static void initKey1Encryption (u8* cmdData, int iCardDevice) {
	key1data.iii = getRandomNumber() & 0x00000fff;
	key1data.jjj = getRandomNumber() & 0x00000fff;
	key1data.kkkkk = getRandomNumber() & 0x000fffff;
	key1data.llll = getRandomNumber() & 0x0000ffff;
	key1data.mmm = getRandomNumber() & 0x00000fff;
	key1data.nnn = getRandomNumber() & 0x00000fff;

    if (iCardDevice) //DSi
      cmdData[7]=0x3D;	// CARD_CMD_ACTIVATE_BF2
    else
      cmdData[7]=CARD_CMD_ACTIVATE_BF;

	cmdData[6] = (u8) (key1data.iii >> 4);
	cmdData[5] = (u8) ((key1data.iii << 4) | (key1data.jjj >> 8));
	cmdData[4] = (u8) key1data.jjj;
	cmdData[3] = (u8) (key1data.kkkkk >> 16);
	cmdData[2] = (u8) (key1data.kkkkk >> 8);
	cmdData[1] = (u8) key1data.kkkkk;
	cmdData[0] = (u8) getRandomNumber();
}

// Note: cmdData must be aligned on a word boundary
static void createEncryptedCommand (u8 command, u8* cmdData, u32 block)
{
	unsigned long iii, jjj;

	if (command != CARD_CMD_SECURE_READ) {
		block = key1data.llll;
	}

	if (command == CARD_CMD_ACTIVATE_SEC) {
		iii = key1data.mmm;
		jjj = key1data.nnn;
	} else {
		iii = key1data.iii;
		jjj = key1data.jjj;
	}

	cmdData[7] = (u8) (command | (block >> 12));
	cmdData[6] = (u8) (block >> 4);
	cmdData[5] = (u8) ((block << 4) | (iii >> 8));
	cmdData[4] = (u8) iii;
	cmdData[3] = (u8) (jjj >> 4);
	cmdData[2] = (u8) ((jjj << 4) | (key1data.kkkkk >> 16));
	cmdData[1] = (u8) (key1data.kkkkk >> 8);
	cmdData[0] = (u8) key1data.kkkkk;

	crypt_64bit_up ((u32*)cmdData);

	key1data.kkkkk += 1;
}

static void cardDelay (u16 readTimeout) {
	if (skipDelay) return;
	/* Using a while loop to check the timeout,
	   so we have to wait until one before overflow.
	   This also requires an extra 1 for the timer data.
	   See GBATek for the normal formula used for card timeout.
	*/
	TIMER_DATA(0) = 0 - (((readTimeout & 0x3FFF) + 3));
	TIMER_CR(0)   = TIMER_DIV_256 | TIMER_ENABLE;
	while (TIMER_DATA(0) != 0xFFFF);

	// Clear out the timer registers
	TIMER_CR(0)   = 0;
	TIMER_DATA(0) = 0;
}

static void waitFrames (int count) {
	while (count-- > 0) {
		while (REG_VCOUNT != 191);
		while (REG_VCOUNT == 191);
	}
}

// Send a KEY1 encrypted command. Depending on the chip type, the secure area delay goes either before the command, or
// between sending it once without data and then again for every 0x200 bytes of data
static void key1Command (u8 command, u32 block, u32 flags, u32* dest, u32 size, u16 readTimeout) {
	u8 cmdData[8] __attribute__ ((aligned));
	createEncryptedCommand (command, cmdData, block);

	if (!normalChip) {
		cardDelay(readTimeout);
		if (size && noGapClock) {
			// The card still sends the bytes of the gaps, so they come with the data
			cardPolledTransfer(flags | CARD_BLK_SIZE(5), readBuffer, sizeof(readBuffer)/sizeof(u32), cmdData);
			for (u32 i = 0; dest != readBuffer && i < size/CARD_DATA_BLOCK_SIZE; i++) {
				tonccpy(dest + i * (CARD_DATA_BLOCK_SIZE/sizeof(u32)), (u8*)readBuffer + 0x910 + i * (CARD_DATA_BLOCK_SIZE + 0x18), CARD_DATA_BLOCK_SIZE);
			}
			return;
		}
		cardPolledTransfer(flags | (size ? CARD_BLK_SIZE(4) | CARD_SEC_LARGE : 0), dest, size/sizeof(u32), cmdData);
		return;
	}

	cardPolledTransfer(flags & ~CARD_BLK_SIZE(7), NULL, 0, cmdData);
	cardDelay(readTimeout);
	if (!size) {
		cardPolledTransfer(flags, NULL, 0, cmdData);
		return;
	}
	for (u32 i = 0; i < size; i += CARD_DATA_BLOCK_SIZE) {
		cardPolledTransfer(flags | CARD_BLK_SIZE(1), dest + i/sizeof(u32), CARD_DATA_BLOCK_SIZE/sizeof(u32), cmdData);
	}
}

static bool headerValid (const u32* header) {
	return ((const u16*)header)[0x15E/2] == swiCRC16(0xFFFF, (void*)header, 0x15E);
}

// Arm7 and arm9 each have their own ROMCTRL, and the card is in reset while the one of the cpu that owns the slot has
// CARD_nRESET off. Turning the slot off clears it in both. If it stays off for arm9, the card is reset the first time
// that the firmware menu or a game uses it from arm9, and doesnt understand encrypted commands any more.
// So turn it on in both before the card is started.
// https://problemkaputt.de/gbatek.htm#dscartridgeioports (Cart Reset)
static void releaseReset (void) {
	ipcSendState(ARM7_CARDON);
	while (ipcRecvState() != ARM9_CARDON);
	REG_ROMCTRL = CARD_nRESET;
	ipcSendState(ARM7_LOADBIN);
	while (ipcRecvState() != ARM9_READY);
}

// Turn the card slot off and on. This also puts the card in reset. (DSi only)
// https://problemkaputt.de/gbatek.htm#dsicontrolregistersscfg
static void powerCycleSlot (int offFrames) {
	while ((REG_SCFG_MC & 0x0C) == 0x0C);
	if ((REG_SCFG_MC & 0x0C) == 0x08) {
		REG_SCFG_MC = (REG_SCFG_MC & ~0x0C) | 0x0C;	// request power off
		for (int i = 0; i < 30 && (REG_SCFG_MC & 0x0C); i++) waitFrames(1);
	}
	waitFrames(offFrames);
	REG_SCFG_MC = (REG_SCFG_MC & ~0x0C) | 0x04;		// on, in reset
	waitFrames(2);
	REG_SCFG_MC = (REG_SCFG_MC & ~0x0C) | 0x08;		// on
	waitFrames(2);
	releaseReset();
}

// Release the card from reset and read its header and chip id. startFrames is how long the card gets to start
static bool readHeader (u32* chipID, int startFrames, u32 dummySize) {
	const u32 rawFlags = CARD_ACTIVATE | CARD_nRESET | CARD_CLK_SLOW | CARD_DELAY1(0x1FFF) | CARD_DELAY2(0x3F);

	REG_AUXSPICNTH = CARD_CR1_ENABLE | CARD_CR1_IRQ;
	waitFrames(2);
	REG_ROMCTRL = CARD_nRESET;
	waitFrames(startFrames);

	// Unencrypted commands: dummy, header, chip id.
	// Only the 0x200 byte DS header is read, also from DSi cards
	cardParamCommand (CARD_CMD_DUMMY, 0, rawFlags | dummySize, NULL, 0);
	cardParamCommand (CARD_CMD_HEADER_READ, 0, rawFlags | CARD_BLK_SIZE(1), headerData, CARD_NDS_HEADER_SIZE/sizeof(u32));
	*chipID = cardReadID(CARD_CLK_SLOW);
	while (REG_ROMCTRL & CARD_BUSY);
	return headerValid(headerData);
}

// Get ROM Chip ID in main data mode, as the firmware does to see if the card was removed
static u32 readMainID (void) {
	u32 id;
	cardParamCommand (CARD_CMD_DATA_CHIPID, 0, portFlags | CARD_ACTIVATE | CARD_nRESET | CARD_BLK_SIZE(7), &id, 1);
	return id;
}

// If the card stopped, the encryption makes something else of its silence each time. This asks for the id, as some
// flashcarts dont give the same data a second time
static bool idIsStable (u32 id) {
	for (int i = 0; i < 4; i++) {
		if (readMainID() != id) return false;
	}
	return true;
}

// From KEY1 mode to main data mode, the same way as the arm7 bios does when a DS is turned on.
// https://problemkaputt.de/gbatek.htm#dscartridgeprotocol
static void unlockCard (const tNDSHeaderExt* ndsHeader) {
	u8 cmdData[8] __attribute__ ((aligned));

	// Port 40001A4h setting for KEY1 commands (usually 001808F8h). The bios enforces a minimum for both gaps
	u32 clock = (ndsHeader->cardControl13 | ndsHeader->cardControlBF) & CARD_CLK_SLOW;
	u32 gap1 = ndsHeader->cardControlBF & 0x1FFF;
	u32 gap2 = (ndsHeader->cardControlBF >> 16) & 0x3F;
	if (gap1 < 0x8F8) gap1 = 0x8F8;
	if (gap2 < 0x18) gap2 = 0x18;
	u32 key1Flags = CARD_ACTIVATE | CARD_nRESET | clock | CARD_DELAY1(gap1 + gap2);
	if (!normalChip && !noGapClock) key1Flags |= CARD_SEC_LARGE;
	u32 secureFlags = CARD_ACTIVATE | CARD_nRESET | CARD_SEC_EN | CARD_SEC_DAT
		| (ndsHeader->cardControlBF & CARD_CLK_SLOW) | CARD_DELAY1(gap1) | CARD_DELAY2(gap2);
	u16 readTimeout = ndsHeader->readTimeout;

	// 3Ciiijjj xkkkkkxx - Activate KEY1 Encryption Mode
	init_keycode (((GameCode*)ndsHeader->gameCode)->key, 2, 8, 0);
	initKey1Encryption (cmdData, 0);
	cardPolledTransfer(CARD_ACTIVATE | CARD_nRESET | (ndsHeader->cardControl13 & CARD_CLK_SLOW), NULL, 0, cmdData);

	// 4llllmmm nnnkkkkk - Activate KEY2 Encryption Mode
	key1Command (CARD_CMD_ACTIVATE_SEC, 0, key1Flags, NULL, 0, readTimeout);

	// Set the KEY2 encryption registers
	REG_ROMCTRL = CARD_nRESET;	// arm7 can reset the card with this on a DSi, so keep it on
	REG_CARD_1B0 = cardSeedBytes[ndsHeader->deviceType & 0x07] | (key1data.nnn << 15) | (key1data.mmm << 27) | 0x6000;
	REG_CARD_1B4 = 0x879b9b05;
	REG_CARD_1B8 = key1data.mmm >> 5;
	REG_CARD_1BA = 0x5c;
	REG_ROMCTRL = CARD_nRESET | CARD_SEC_SEED | CARD_SEC_EN | CARD_SEC_DAT;

	// Update the DS card flags to suit KEY2 encryption
	key1Flags |= CARD_SEC_EN | CARD_SEC_DAT;

	// 1lllliii jjjkkkkk - 2nd Get ROM Chip ID / Get KEY2 Stream
	key1Command (CARD_CMD_SECURE_CHIPID, 0, key1Flags | CARD_BLK_SIZE(7), NULL, 0, readTimeout);

	// 2bbbbiii jjjkkkkk - Get Secure Area Block. Cards with the arm9 binary outside of 0x4000-0x7FFF dont have one
	u32 arm9Src = ndsHeader->arm9romOffset;
	bool hasSecureArea = (arm9Src >= CARD_SECURE_AREA_OFFSET) && (arm9Src < CARD_DATA_OFFSET);
	if (hasSecureArea) {
		for (u32 block = arm9Src >> 12; block < (CARD_DATA_OFFSET >> 12); block++) {
			key1Command (CARD_CMD_SECURE_READ, block, secureFlags,
				keepSecure ? readBuffer : secureArea + ((block << 12) - CARD_SECURE_AREA_OFFSET)/sizeof(u32), 0x1000, readTimeout);
		}
	}

	// Alllliii jjjkkkkk - Enter Main Data Mode
	key1Command (CARD_CMD_DATA_MODE, 0, key1Flags, NULL, 0, readTimeout);
}

// The encrypted part of the secure area, after it was read
static void finishSecureArea (const tNDSHeaderExt* ndsHeader) {
	u32 arm9Src = ndsHeader->arm9romOffset;
	if (arm9Src < CARD_SECURE_AREA_OFFSET || arm9Src >= CARD_DATA_OFFSET) return;
	u32* start = secureArea + ((arm9Src & ~0xFFF) - CARD_SECURE_AREA_OFFSET)/sizeof(u32);
	decryptSecureArea (((GameCode*)ndsHeader->gameCode)->key, start, 0);

	// Clear the tag if there is one, otherwise destroy the encrypted part. Not an error, flashcarts dont have it
	bool hasTag = (start[0] == 0x72636e65 /*'encr'*/ && start[1] == 0x6a624f79 /*'yObj'*/);
	for (int i = 0; i < (hasTag ? 2 : 0x200); i++) start[i] = 0xe7ffdeff;
}

// Go to main data mode with the header that was read. Returns if the card answers there
static bool openCard (tNDSHeaderExt* ndsHeader, u32* chipID) {
	toncset(ndsHeader, 0, sizeof(*ndsHeader));
	tonccpy(ndsHeader, headerData, CARD_NDS_HEADER_SIZE);

	normalChip = ((*chipID) & 0x80000000) != 0;		// ROM chip ID MSB

	// Port 40001A4h setting for normal reads (command B7). These are always KEY2 encrypted, and the firmware turns the
	// flags for it on as well, as they can be missing in the header
	portFlags = (ndsHeader->cardControl13 & ~(CARD_BLK_SIZE(7) | CARD_WR)) | CARD_SEC_CMD | CARD_SEC_EN | CARD_SEC_DAT;

	if (slowRead) portFlags |= CARD_CLK_SLOW;

	unlockCard(ndsHeader);

	// These only answer after some time, and if the first command is a read. They give out their data in a fixed order, so
	// this has to be the data that is needed first
	firstBlockSrc = 0;
	if (noGapClock) {
		if (!readDelay) readDelay = READ_DELAY_LONG;
		waitFrames(60);
		if (ndsHeader->bannerOffset >= CARD_DATA_OFFSET) {
			cardRead(ndsHeader->bannerOffset, firstBlock, CARD_DATA_BLOCK_SIZE);
			firstBlockSrc = ndsHeader->bannerOffset;
		}
	}

	// B8 - 3rd Get ROM Chip ID. The firmware keeps comparing this with the stored id to see if the card was removed, so
	// store this one. Flashcarts dont always return the same id as for the first command
	*chipID = readMainID();
	return idIsStable(*chipID);
}

// Wait until an R4 has started. Returns false if it doesnt answer, or never gets ready.
// This is the command that its own program waits with, without encryption
static bool waitR4 (u32 port, u32 chipID) {
	u32 last = 0;
	for (int frames = 0, silent = 0; frames < 480 && silent < 60; frames++, silent++) {
		u32 data = 0xFFFFFFFF;
		cardParamCommand (0xB0, 0, port | CARD_ACTIVATE | CARD_nRESET | CARD_BLK_SIZE(7), &data, 1);
		if ((data & 7) == 4 && (last & 7) == 4) return true;
		if (data != 0 && data != 0xFFFFFFFF && data != chipID) silent = 0;
		last = data;
		waitFrames(1);
	}
	return false;
}

// The R4 of r4-dsl.net needs a second in main data mode before it answers. After it was asked for its id there it doesnt take
// encrypted commands any more, and its own program doesnt use them. So load the program first, and ask for the id after that
static bool openCardUnencrypted (tNDSHeaderExt* ndsHeader, u32* chipID) {
	toncset(ndsHeader, 0, sizeof(*ndsHeader));
	tonccpy(ndsHeader, headerData, CARD_NDS_HEADER_SIZE);

	u32 arm9End = ndsHeader->arm9romOffset + ndsHeader->arm9binarySize;
	u32 arm7Start = ndsHeader->arm7romOffset;
	u32 arm7End = arm7Start + ndsHeader->arm7binarySize;
	if (ndsHeader->arm9romOffset < CARD_SECURE_AREA_OFFSET || ndsHeader->arm9romOffset >= CARD_DATA_OFFSET
		|| arm9End > CARD_EARLY_MAX || arm7Start < CARD_DATA_OFFSET || arm7Start < arm9End || (arm7Start & 3)
		|| arm7End < arm7Start || arm7End > CARD_EARLY_MAX) return false;

	normalChip = ((*chipID) & 0x80000000) != 0;
	portFlags = (ndsHeader->cardControl13 & ~(CARD_BLK_SIZE(7) | CARD_WR)) | CARD_SEC_CMD | CARD_SEC_EN | CARD_SEC_DAT;
	unlockCard(ndsHeader);
	waitFrames(60);

	if (arm9End > CARD_DATA_OFFSET) cardRead(CARD_DATA_OFFSET, secureArea + CARD_SECURE_AREA_SIZE/sizeof(u32), arm9End - CARD_DATA_OFFSET);
	cardRead(arm7Start, secureArea + (arm7Start - CARD_SECURE_AREA_OFFSET)/sizeof(u32), ndsHeader->arm7binarySize);
	readMainID();
	finishSecureArea(ndsHeader);

	ndsHeader->cardControl13 = (ndsHeader->cardControl13 & ~(CARD_BLK_SIZE(7) | CARD_WR | CARD_SEC_CMD | CARD_SEC_DAT)) | CARD_CLK_SLOW;
	if (!waitR4(ndsHeader->cardControl13, *chipID)) return false;
	secureEnd = arm7End;
	cardUnencrypted = true;
	return true;
}

static bool secureValid (const tNDSHeaderExt* ndsHeader) {
	u32 arm9Src = ndsHeader->arm9romOffset;
	return swiCRC16(0xFFFF, (u8*)secureArea + arm9Src - CARD_SECURE_AREA_OFFSET, CARD_DATA_OFFSET - arm9Src) == ndsHeader->secureCRC16;
}

// Start the card again with the settings that worked
static bool restartCard (tNDSHeaderExt* ndsHeader, u32* chipID) {
	powerCycleSlot(30);
	return readHeader(chipID, 30, CARD_BLK_SIZE(5)) && openCard(ndsHeader, chipID);
}

// Some flashcarts stop to answer while they are read. Returns if the card still works
bool cardAlive (u32 chipID) {
	return cardUnencrypted || idIsStable(chipID);
}

// Wait until there is a card in the slot, or none, for half a second. (DSi only)
static void waitCard (bool inserted) {
	for (int frames = 0; frames < 30; frames++) {
		waitFrames(1);
		if (inserted == ((REG_SCFG_MC & 1) != 0)) frames = -1;	// bit 0: no card
	}
}

// The R4i V2.0 can stop while it is loaded. It may work after it was taken out if turning the slot off and on doesnt help
bool cardCanReinsert (void) {
	return canRestart && noGapClock;
}

// The R4i V2.0 stops after about 0x80000 bytes, with both clocks. So give it time between the reads, more at first
static void changeReadDelay (void) {
	if (readDelay) readDelay = (readDelay == READ_DELAY_SHORT) ? READ_DELAY_LONG : READ_DELAY_SHORT;
}

bool cardReinsert (tNDSHeaderExt* ndsHeader, u32* chipID) {
	const u16 crc = ndsHeader->headerCRC16;
	cardUnreliable = true;
	slowRead = false;
	if (readDelay) readDelay = READ_DELAY_LONG;
	for (int i = 0; i < 3; i++) {
		arm9_errorCode = ERR_STS_REINSERT;
		waitCard(false);
		waitCard(true);
		arm9_errorCode = ERR_STS_RELOAD;
		powerCycleSlot(0);
		if (readHeader(chipID, 60, CARD_BLK_SIZE(5)) && ((const u16*)headerData)[0x15E/2] == crc
			&& openCard(ndsHeader, chipID)) return true;
	}
	return false;
}

// Start the card again, to read it from the beginning
bool cardReopen (tNDSHeaderExt* ndsHeader, u32* chipID, bool slow) {
	if (!canRestart) return false;
	cardUnreliable = true;
	slowRead = slow;
	changeReadDelay();
	// These mostly stop at the same place if the encryption is the same, so use another one each time
	if (!randomSeed) randomSeed = REG_VCOUNT + 1;
	for (int i = 0; i < 4; i++) {
		if (restartCard(ndsHeader, chipID)) return true;
	}
	return false;
}

// Some flashcarts have wrong bits in the secure area, not all of them in every read. In the R4i V2.0 these are always bits
// that should be 0, so a bit is right if it was 0 once. For others, take what most of the reads have
static void combineSecure (const u32* copies, int count, bool most) {
	const u32 words = CARD_SECURE_AREA_SIZE/sizeof(u32);
	for (u32 w = 0; w < words; w++) {
		u32 value = 0;
		for (u32 bit = 1; bit; bit <<= 1) {
			int set = 0;
			for (int k = 0; k < count; k++) if (copies[k * words + w] & bit) set++;
			if (most ? set * 2 > count : set == count) value |= bit;
		}
		secureArea[w] = value;
	}
}

// Bits that are wrong in every read of an R4i V2.0. Only changed if the checksum is right with it
static bool fixWeakBits (const tNDSHeaderExt* ndsHeader) {
	static const struct { u16 offset; u8 bit; } weak[] = { {0x1655, 0x10}, {0x3B60, 0x40}, {0x3B79, 0x80} };
	u32 before[3];
	for (int i = 0; i < 3; i++) {
		u32* word = &secureArea[weak[i].offset/sizeof(u32)];
		before[i] = *word;
		*word &= ~((u32)weak[i].bit << ((weak[i].offset & 3) * 8));
	}
	if (secureValid(ndsHeader)) return true;
	for (int i = 0; i < 3; i++) secureArea[weak[i].offset/sizeof(u32)] = before[i];
	return false;
}

// Read the secure area until its checksum is right. Flashcarts can have a wrong checksum in the header, so it is also right
// if it is the same twice, except for the ones that are known to have wrong bits
static bool repairSecure (tNDSHeaderExt* ndsHeader, u32* chipID) {
	u32* copies = (u32*)SECURE_COPIES;		// not used by anything until the card is loaded
	const u32 words = CARD_SECURE_AREA_SIZE/sizeof(u32);
	bool open = true;
	int count = 0;

	for (int i = 0; i < 8; i++) {
		if (i) open = restartCard(ndsHeader, chipID);
		if (!open) continue;
		if (secureValid(ndsHeader)) {
			if (i) cardUnreliable = true;
			return true;
		}
		for (int k = 0; k < count && !noGapClock; k++) {
			bool same = true;
			for (u32 w = 0; w < words && same; w++) same = copies[k * words + w] == secureArea[w];
			if (same) return true;
		}
		tonccpy(copies + count * words, secureArea, CARD_SECURE_AREA_SIZE);
		count++;
		cardUnreliable = cardUnreliable || count > 2;
		for (int most = 0; most < 2; most++) {
			combineSecure(copies, count, most);
			if (secureValid(ndsHeader) || (noGapClock && fixWeakBits(ndsHeader))) {
				cardUnreliable = true;
				return true;
			}
		}
	}
	combineSecure(copies, count, !noGapClock);
	return open;
}

static int finishCard (tNDSHeaderExt* ndsHeader, u32* chipID, bool canPowerCycle) {
	cardUnreliable = noGapClock;
	canRestart = canPowerCycle;
	u32 arm9Src = ndsHeader->arm9romOffset;
	bool open = true;

	if (canPowerCycle && arm9Src >= CARD_SECURE_AREA_OFFSET && arm9Src < CARD_DATA_OFFSET) open = repairSecure(ndsHeader, chipID);
	finishSecureArea(ndsHeader);
	keepSecure = true;
	for (int i = 0; !open && i < 4; i++) open = restartCard(ndsHeader, chipID);
	return open ? ERR_NONE : ERR_LOAD_OTHR;
}

// Start the card the same way as the arm7 bios does when a DS is turned on
int cardInit (tNDSHeaderExt* ndsHeader, u32* chipID, const u32* knownHeader, u32 knownChipID, bool canPowerCycle)
{
	// The card is held in reset since the arm9 handed it over, as our ROMCTRL is still 0.
	// Release it, and give it time to start before talking to it. Flashcarts can be slow.
	// On a DSi also turn it off, so that it starts the same way as when a DS is turned on
	if (canPowerCycle) powerCycleSlot(30);
	bool valid = readHeader(chipID, canPowerCycle ? 30 : 8, CARD_BLK_SIZE(5));

	// Some flashcarts dont start over from only a reset
	for (int i = 1; !valid && canPowerCycle && i < 3; i++) {
		powerCycleSlot(10);
		valid = readHeader(chipID, i * 30, i == 1 ? CARD_BLK_SIZE(5) : CARD_BLK_SIZE(1));
	}

	// The card responds, but wont give its header a second time
	if (!valid && knownChipID == *chipID && headerValid(knownHeader)) tonccpy(headerData, knownHeader, CARD_NDS_HEADER_SIZE);

	// Check header CRC
	if (!headerValid(headerData)) {
		return ERR_HEAD_CRC;
	}

	if (openCard(ndsHeader, chipID) || !canPowerCycle) return finishCard(ndsHeader, chipID, canPowerCycle);

	// Some flashcarts have the older chip type in their id, but dont expect the clock pulses in the gaps that it has
	noGapClock = true;
	powerCycleSlot(30);
	if (readHeader(chipID, 30, CARD_BLK_SIZE(5)) && openCard(ndsHeader, chipID)) return finishCard(ndsHeader, chipID, true);
	noGapClock = false;

	for (int i = 0; i < 3; i++) {
		powerCycleSlot(30);
		if (readHeader(chipID, 30, CARD_BLK_SIZE(5)) && openCardUnencrypted(ndsHeader, chipID)) return ERR_NONE;
	}

	// Try it again after a longer time without power
	powerCycleSlot(120);
	if (readHeader(chipID, 60, CARD_BLK_SIZE(5)) && openCard(ndsHeader, chipID)) return finishCard(ndsHeader, chipID, true);

	// Some flashcarts only work after they were taken out
	for (int count = 0; count < 3; count++) {
		arm9_errorCode = ERR_STS_REINSERT;
		waitCard(false);
		waitCard(true);
		for (int i = 0; i < 4; i++) {
			skipDelay = i & 1;
			noGapClock = i & 2;
			powerCycleSlot(i ? 30 : 0);
			if (readHeader(chipID, 15 + i * 15, CARD_BLK_SIZE(5)) && openCard(ndsHeader, chipID)) return finishCard(ndsHeader, chipID, true);
		}
		skipDelay = noGapClock = false;
		powerCycleSlot(30);
		if (readHeader(chipID, 30, CARD_BLK_SIZE(5)) && openCardUnencrypted(ndsHeader, chipID)) return ERR_NONE;
	}
	return ERR_LOAD_OTHR;
}

void cardRead (u32 src, u32* dest, size_t size)
{
	size_t readSize;

	if (src >= CARD_SECURE_AREA_OFFSET && src < secureEnd) {
		// Read data from secure area
		readSize = src + size < secureEnd ? size : secureEnd - src;
		tonccpy (dest, (u8*)secureArea + src - CARD_SECURE_AREA_OFFSET, readSize);
		src += readSize;
		dest += readSize/sizeof(*dest);
		size -= readSize;
	}

	while (size > 0) {
		readSize = size < CARD_DATA_BLOCK_SIZE ? size : CARD_DATA_BLOCK_SIZE;
		if (firstBlockSrc && src == firstBlockSrc) {
			tonccpy (dest, firstBlock, readSize);
			firstBlockSrc = 0;
		} else {
			cardParamCommand (CARD_CMD_DATA_READ, src,
				portFlags | CARD_ACTIVATE | CARD_nRESET | CARD_BLK_SIZE(1),
				dest, (readSize + 3)/sizeof(*dest));	// length is in words
			if (readDelay) cardDelay(readDelay);
		}
		src += readSize;
		dest += readSize/sizeof(*dest);
		size -= readSize;
	}
}

