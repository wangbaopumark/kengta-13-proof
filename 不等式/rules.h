// C11, GCC or Clang. Compile with -O3. No external libraries or input files.
// All indices are zero-based. Position = 13*y+x. Each bit denotes one cell.
#ifdef BROWSER
typedef unsigned long long uint64_t;
typedef unsigned int uint32_t;
#define UINT64_C(i) i##ULL
#define UINT64_MAX (~0ULL)
#define assert(c) do {if (!(c)) __builtin_trap();} while(0)
#define abort() __builtin_trap()
#else
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <assert.h>
#endif
typedef uint64_t Bits;
#define bit(i) (UINT64_C(1)<<(i))
#define pop(x) __builtin_popcountll(x)
static int take(Bits *x) {
    int i=__builtin_ctzll(*x);
    *x &= *x-1;
    return i;
}

static const int map[169]={
27,32,205,0,1,86,90,229,86,1,27,49,28,
1,1,0,0,1,1,86,245,32,29,1,209,1,
34,0,217,0,47,1,27,1,221,0,0,0,31,
0,1,1,1,1,1,27,1,47,1,202,0,1,
221,226,28,27,1,33,211,0,1,1,0,1,28,
31,0,1,1,1,1,1,0,1,210,27,209,32,
28,203,0,226,32,49,1,205,0,32,1,29,1,
1,1,1,209,1,1,1,0,1,1,1,226,27,
210,27,1,32,29,1,47,0,28,1,1,0,1,
32,1,0,221,1,1,1,1,1,0,0,0,0,
49,205,0,0,203,0,45,202,0,0,210,0,0,
1,0,1,1,47,27,49,1,226,1,28,1,1,
27,202,0,31,1,1,0,1,49,32,217,31,0,
};
enum { START=162, BLACK=7, RED=20, NM=25, NW=61 };
typedef struct { Bits items, walls, enemies; } Reach;
static Reach around[169];
static int monster[NM],wall[NW],indexOf[169],redIndex;
static Bits kind[50];
static int seen[169],epoch;

// Flood only plain terrain and collectible cells, stopping at the frontier.
// The origin itself (start or a cleared obstacle) is already open.
static void visit(int p,int origin,Reach *r) {
    if (seen[p]==epoch) return;
    seen[p]=epoch;
    int v=map[p];
    if (p!=origin) {
        if (v==86 || v==90 || v==229) return;
        if (v==1) { r->walls |= bit(indexOf[p]); return; }
        if (v>=200) { r->enemies |= bit(indexOf[p]); return; }
        if (v) r->items |= bit(indexOf[p]);
    }
    if (p>=13) visit(p-13,origin,r);
    if (p<156) visit(p+13,origin,r);
    if (p%13) visit(p-1,origin,r);
    if (p%13!=12) visit(p+1,origin,r);
}
static Reach join(Reach a,Reach b) {
    return (Reach){a.items|b.items,a.walls|b.walls,a.enemies|b.enemies};
}
static Reach extend(Reach r,Bits set,const int *cells) {
    while(set) r=join(r,around[cells[take(&set)]]);
    return r;
}
static int income(Bits x) {
    return 200+25*pop(x&kind[31])+75*pop(x&kind[32])
              +18*pop(x&kind[33])+178*pop(x&kind[34]);
}
static void prepare(void) {
    int m=0,w=0,n=0;
    for (int p=0;p<169;p++) {
        int v=map[p];
        if (v==1) { assert(w<NW); wall[w]=p; indexOf[p]=w++; }
        else if (v>=200 && v!=229) {
            assert(m<NM); monster[m]=p; indexOf[p]=m++;
        } else if (v && v<86) {
            assert(v<50 && n<64); kind[v]|=bit(n); indexOf[p]=n++;
        }
    }
    assert(m==NM && w==NW && map[RED]==245 && map[BLACK]==229);
    assert(map[6]==90 && map[5]==86 && map[8]==86 && map[19]==86);
    assert(pop(kind[27])==10 && pop(kind[28])==6 && pop(kind[29])==3);
    assert(pop(kind[47])==4 && pop(kind[49])==5 && income(UINT64_MAX)==1096);
    redIndex=indexOf[RED];
    for (int p=0;p<169;p++) if (p==START || map[p]==1 || (map[p]>=200 && p!=BLACK)) {
        epoch++; visit(p,p,&around[p]);
    }
}
static int positive(int x) { return x>0?x:0; }
// Optimistic damage. a,d include ALL accessible red and blue gems.
// s is shield in HP units, h is hatred. Impossible hits cost more than all HP.
static int loss(int v,int a,int d,int s,int h) {
    int raw;
    switch(v) {
    case 202: raw=(54/(a-5))*(21-d); break;
    case 203: raw=(25/(a-6))*(18-d); break;
    case 205: if(a<=12) return 9999;
              raw=(64/(a-12))*8; break;
    case 209: raw=(27/(a-5))*2*(83-d); break;
    case 210: case 211:
        raw=9999;
        for (int delta=1;delta<=a-10;delta++) {
            int cost=((v==210?99:124)/delta)*delta;
            if(cost<raw) raw=cost;
        }
        break;
    case 217: raw=27*(20-d); break;
    case 221: return (69/(a-8))*(24-d)+2*s+h;
    case 226: raw=(1+69/a)*2*(30-d); break;
    case 245: if(a<=18) return 9999;
              raw=(87/(a-18))*positive(15-d); break;
    case 229: raw=(99/(a-11))*(49-d); break;
    default: abort();
    }
    return positive(raw-s);
}

// Same wall set is implicit. For equal killed masks, smaller is better
// in all four other fields. Store exact masks, no probabilistic hashing.
typedef struct {
    uint32_t killed;
    int spent, bombs, hate, shieldCount;
} Label;
// Tolls for never-entered rooms, in HP. Upper bound each tool discount.
static int small(int a,int b) {return a<b?a:b;}
static int large(int a,int b) {return a>b?a:b;}
#define UN(p) ((x & bit(indexOf[p])) == 0)
static int budget(Bits x,int n,Label s,int a,int v) {
    int p=4-n, t=5-s.bombs;
    int guard=small(v,(a==19?48:40)+20*s.shieldCount);
    int bat=small(v,a==19?42:34);
    int A=UN(0)*small(v,a==19?50:42), C=UN(10)*v;
    int E=UN(26)*small(78,guard), F=UN(32)*small(87,v), G=UN(47)*guard;
    int H=UN(54)*small(90,v), L=UN(64)*small(a==19?87:86,v);
    int O=UN(82)*small(v,82), P=UN(87)*bat, S=UN(103)*small(v,82);
    int T=UN(105)*(small(v,a==19?65:60)-bat), U=UN(107)*small(85,guard);
    int W=UN(117)*bat, Y=UN(164)*small(v,78);
    int z=A+C+E+F+G+H+L+O+P+S+T+U+W+Y-v*t;
    // Only these pairs can share a dig. AE may be waived only once.
    int saving[]={A+E,F+G,L+S,O+U,T+U,T+W,v,v,v,v};
    for(int i=0;i<p;i++) {
        int j=i;
        for(int k=i+1;k<10;k++) if(saving[k]>saving[j]) j=k;
        z-=saving[j]; saving[j]=saving[i];
    }
    if(a==19) z-=large(T,large(S,positive(H-12)));
    return (a==19?366:333)+z+s.spent;
}
static int expensive(Bits x,int n,Label s) {
    if(s.spent>750) return 1;
    for(int a=20;a>=19 && a>=10+pop(x&kind[27]);a--) {
        if(budget(x,n,s,a,82)<=1083 && budget(x,n,s,a,106)<=1083
           && budget(x,n,s,a,60)<=1083) return 0;
    }
    return 1;
}
// If the hand calculation applies, this is an accepting boundary.
static int endgame(Bits w,Label s) {
    return (w==0x1010002000008ULL || w==0x1010010000008ULL)
        && (s.killed&~0x100000u)==0x83b74u && s.bombs==3;
}
// Without tools, even granting each affordable victory for free
// cannot increase attack to 19 or supply a new tool.
static int stuck(Reach r,int n,Label s) {
    Bits done=s.killed;
    for(;;) {
        Bits x=r.items;
        int a=10+pop(x&kind[27]),d=10+pop(x&kind[28]),q=pop(x&kind[29]);
        if(a>=19 || pop(x&kind[47])>n || pop(x&kind[49])>s.bombs) return 0;
        Bits old=done;
        for(Bits f=r.enemies&~done;f;) {
            int i=take(&f),e=map[monster[i]];
            int z=loss(e,a,d,10*(e==221?s.shieldCount:q),0);
            if(z+s.spent<income(x) && z+s.spent<=750) {
                r=join(r,around[monster[i]]); done|=bit(i);
            }
        }
        if(old==done) return 1;
    }
}
static inline int closed(Bits w,Reach r,Label s) {
    return endgame(w,s) || expensive(r.items,pop(w),s) || stuck(r,pop(w),s);
}



