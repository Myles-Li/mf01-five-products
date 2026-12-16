// Mod 13 only. Every variable named in uv:... must be known nonzero.
#define FROBENIUS
#define LOWER_WEIGHT
#define ORDINARY_UNITS
#ifndef ALT_CHECK
#define EARLY_RELEASE
#define PACK_13
#define INLINE_PACK
#else
#define PLAIN
#endif
#define RECTANGLE
#define TARGET_LIMIT 64
#include "border_rank.cpp"
