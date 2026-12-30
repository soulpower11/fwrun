// fwrun
// entrypoint

#include "main.h"

#include <nds.h>
#include <string.h>
#include <fat.h>
#include <unistd.h>

#include "config.h"
#include "fwpatch.h"
#include "loader_arm9.h"
#include "prefcompat.h"
#include "encryption.h"
#include "nds_card.h"
#include "tonccpy.h"

#ifdef EMBEDDED_FIRMWARE
#include "firmware_bin.h"
#else
#define NEED_FAT
#endif
#ifdef EMBEDDED_BIOS7
#include "bios7_bin.h"
#else
#define NEED_FAT
#endif

fwunpackParams params;
FILE* image;

void hang() {
	while(1) swiWaitForVBlank();
}

int fwRead() {

#ifndef EMBEDDED_BIOS7
	printf("reading bios7.bin...");
	FILE* bios7 = openDataFile("bios7.bin");
	if (!bios7) {
		printf("\nbios7.bin not found!\n");
		return 1;
	}
	fseek(bios7, BIOS7_KEY1_OFFSET, SEEK_SET);
	params.key1data = malloc(KEY1_SIZE);
	fread(params.key1data, 1, KEY1_SIZE, bios7);
	fclose(bios7);
#else
	printf("using embedded bios7...");
	params.key1data = bios7_bin + BIOS7_KEY1_OFFSET;
#endif
	printf("got key1 (%X,%X)\n", (unsigned int)params.key1data, swiCRC16(0xFFFF, params.key1data, KEY1_SIZE));

	printf("reading header...");
	image = openFirmware();
	if (!image) {
		printf("\n%s%s not found!\n", config.firmware[0] == '/' ? "" : config.folder, config.firmware);
		return 1;
	}
	/*fseek(fw_bin, 0, SEEK_END);
	size_t fw_size = ftell(fw_bin);
	fseek(fw_bin, 0, SEEK_SET);*/
	params.fwhdr = malloc(sizeof(fwHeader));
	fread(params.fwhdr, 1, sizeof(fwHeader), image);
	//fclose(fw_bin);
	printf("0x%06X\n", sizeof(fwHeader));

	return 0;
}


void InitGUI() {
	// Enable console
	videoSetModeSub(MODE_0_2D | DISPLAY_BG0_ACTIVE);
	vramSetBankC(VRAM_C_SUB_BG_0x06200000);
	REG_BG0CNT_SUB = BG_MAP_BASE(4) | BG_COLOR_16 | BG_TILE_BASE(6) | BG_PRIORITY(0);
	consoleInit(NULL, 0, BgType_Text4bpp, BgSize_T_256x256, 4, 6, false, true);
	// Start console with white on white for invisible text. ShowText function will undo this if halt occurs.
	// Previous text is preserved this way so that load process can be shown if error occurs.
	// Otherwise it will be a smooth transition into firmware boot. :D
	// Use Debug compile flag to always show text.
	BG_PALETTE_SUB[0] = RGB15(31,31,31);
	BG_PALETTE_SUB[255] = RGB15(31,31,31);
}

void ShowText() {
	BG_PALETTE_SUB[0] = RGB15(31,31,31);
	BG_PALETTE_SUB[255] = RGB15(0,0,0);
}

void HideText() {
	BG_PALETTE_SUB[255] = RGB15(31,31,31);
}

void warn(const char* message) {
	ShowText();
	printf("\n%s\nPress A to continue...\n", message);
	do {
		swiWaitForVBlank();
		scanKeys();
	} while (!(keysDown() & KEY_A));
#ifndef DEBUGMODE
	HideText();
#endif
}

static bool readLoaderPart(FILE* file, const u32* header, u32 source) {
	return !fseek(file, header[0], SEEK_SET) && fread((void*)source, 1, header[3], file) == header[3];
}

// Some flashcarts have no program that works on a DSi. For those, a loader from the SD card can be started when the card is
// chosen in the menu. It is named after the game code in the header of the card
static void loadLoader(const u32* cardHeader) {
	const char* code = (const char*)cardHeader + 0xC;
	for (int i = 0; i < 4; i++) {
		if (!((code[i] >= 'A' && code[i] <= 'Z') || (code[i] >= '0' && code[i] <= '9'))) return;
	}
	char name[20];
	// The R4 of r4-dsl.net has the same game code as other R4s
	bool r4dsl = !memcmp(code, "ASMA", 4) && cardHeader[0x60/4] == 0x00586000 && cardHeader[0x6C/4] >> 16 == 0x201E;
	if (r4dsl) strcpy(name, "cards/R4DS_DSL.nds");
	else snprintf(name, sizeof(name), "cards/%.4s.nds", code);
	FILE* file = openDataFile(name);
	if (!file) return;

	// for both cpus: offset in the file, start address, address, size
	u32 header[0x40/sizeof(u32)];
	const u32* arm9 = header + 0x20/sizeof(u32);
	const u32* arm7 = header + 0x30/sizeof(u32);
	bool valid = fread(header, 1, sizeof(header), file) == sizeof(header)
		&& arm9[3] && arm7[3] && arm7[3] <= LOADER_ARM7_MAX && arm9[3] <= LOADER_END - LOADER_START - LOADER_ARM7_MAX
		&& arm9[2] >= 0x02000000 && arm9[2] < LOADER_START && arm9[3] <= LOADER_START - arm9[2]
		&& arm7[2] >= 0x02300000		// the bootloader puts it somewhere else until it is started
		&& !((arm9[2] | arm7[2]) & 3)
		&& (u32)sbrk(0) <= LOADER_START - 0x10000;	// not in use by malloc

	u32 source7 = LOADER_START + ((arm9[3] + 0x1F) & ~0x1F);
	if (valid) valid = readLoaderPart(file, arm9, LOADER_START) && readLoaderPart(file, arm7, source7);
	fclose(file);
	if (!valid) {
		warn("The loader for this card can't\nbe used. Starting without it.");
		return;
	}
	params.loader9.source = LOADER_START;
	params.loader9.execute = arm9[1];
	params.loader9.destination = arm9[2];
	params.loader9.size = arm9[3];
	params.loaderUnencrypted = r4dsl;
	params.loader7.source = source7;
	params.loader7.execute = arm7[1];
	params.loader7.destination = arm7[2];
	params.loader7.size = arm7[3];
}

// Returns if the card can be used. Remembers its header, in case the bootloader cant read it again
static bool useCard(const u32* header, u32 chipID) {
	if (isValidHeader(header)) {
		memcpy(params.cardHeader, header, sizeof(params.cardHeader));
		params.cardChipID = chipID;
		return true;
	}
	const u16* header16 = (const u16*)header;
	ShowText();
	printf("\nchip id    %08X\nstart      %08X %08X\nlogo crc   %04X\nheader crc %04X, should be %04X\n",
		(unsigned int)chipID, (unsigned int)header[0], (unsigned int)header[1], header16[0x15C/2],
		header16[0x15E/2], swiCRC16(0xFFFF, (void*)header, 0x15E));
	warn("The DS Card couldn't be read.\nStarting without it.");
	return false;
}

int main(void) {

	InitGUI();
#ifdef DEBUGMODE
	ShowText();
#endif

	memset(&params, 0, sizeof params);
	params.isDsi = isDSiMode();
	
	printf("fwrun\n\n");

	if (!fatInitDefault()) {
		ShowText();
		printf("fat init failure!\n");
		hang();
		return 1;
	}

	loadConfig();

	if (fwRead()) {
		ShowText();
		printf("error!\n");
		hang();
		return 1;
	}

	printf("1) begin unpacking\n");
	if (fwunpack_stage1()) {
		ShowText();
		printf("unpacking boot code failed!\n");
		hang();
		return 1;
	}

	printf("2) patch bootcode\n");
	if (fwpatch()) {
		ShowText();
		printf("patching failed!\n");
		hang();
		return 1;
	}

	printf("3) finish unpacking\n");
	if (fwunpack_stage3()) {
		ShowText();
		printf("unpacking gui failed!\n");
		hang();
		return 1;
	}

	printf("4) patch preferences\n");
	patch_preferences();

	printf("5) pass control to firmware\n");
	
	consoleClear();
	
	if (!isDSiMode()) {
		ShowText();
		ALIGN(4) u32 ndsHeader[0x80];
		getHeader (ndsHeader);
		bool noCart = false;
		printf("Remove DS Card\nPress B to skip...");
		do {
			swiWaitForVBlank();
			scanKeys();
			if(keysDown() & KEY_B) { noCart = true; break; }
			getHeader (ndsHeader);
		} while (ndsHeader[0] != 0xFFFFFFFF);
		consoleClear();
		printf("Insert DS Card\nPress B to skip...");
		do {
			swiWaitForVBlank();
			scanKeys();
			if(keysDown() & KEY_B) { noCart = true; break; }
			getHeader (ndsHeader);
		} while (ndsHeader[0] == 0xFFFFFFFF);
		if (!noCart) {
			for(int i = 0; i < 30; i++)swiWaitForVBlank();
			getHeader (ndsHeader);
			if (useCard(ndsHeader, getChipID())) params.hasCart = 0x00000001;
		}
		consoleClear();
	} else if (REG_SCFG_EXT & BIT(31)) {
		bool CartWasMissing = (REG_SCFG_MC == 0x11);
		if (!CartWasMissing) {
			static u32 cardHeader[0x200/sizeof(u32)];
			u32 chipID = 0;
			// boot without the cart if it cant be read
			checkCard(cardHeader, &chipID);
			if (useCard(cardHeader, chipID)) {
				params.hasCart = 0x00000001;
				loadLoader(cardHeader);
			}
			consoleClear();
		}
	}
	
	
	loader_run();

	return 0;
}

