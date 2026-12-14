// SIMD128 kernels for the browser. No external runtime. JavaScript supplies
// a 16-byte aligned buffer with a zero word to the left, and 16 spare bytes
// to the right. Save points, frame translations and the UI are in JS.
typedef unsigned U;
typedef unsigned char Byte;
typedef unsigned short U16;
typedef U Vec __attribute__((vector_size(16), aligned(4), may_alias));

void right(U *x, U width, U words, U ticks) {
    while (ticks--) {
        width -= 2;
        U end = (width+31)/32;
        if (end > words) end = words;
        for (U i=0; i<end; i+=4) {
            Vec a=*(Vec*)(x+i), b=*(Vec*)(x+i+1);
            *(Vec*)(x+i)=a ^ ((a>>1) | (b<<31) | (a>>2) | (b<<30));
        }
    }
}

void left(U *x, U words, U ticks) {
    while (ticks--) {
        for (U n=(words+3)&~3u; n>0;) {
            n-=4;
            Vec a=*(Vec*)(x+n), b=*(Vec*)(x+n-1);
            *(Vec*)(x+n)=((a<<2) | (b>>30)) ^ (a | (a<<1) | (b>>31));
        }
    }
}

// Use a 32 KiB lookup table to undo three clock ticks per byte. Only
// multiples of three ticks are required by the scheduled test compiler.
void undo(Byte *data, U size, U ticks, U16 *table, Byte *drive) {
    for (U t=ticks;t>=3;t-=3) {
        U state=(drive[(t-1)%384]<<8)|(drive[(t-2)%384]<<10)|(drive[(t-3)%384]<<12);
        for (U j=0;j<size;++j) {
            state=table[(state&0x3f00)|data[j]];
            data[j]=(Byte)state;
        }
    }
}
