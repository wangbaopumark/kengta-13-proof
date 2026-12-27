#include "rules.h"
static FILE *file;
typedef struct { Label *data; int size,capacity; } List;
static void append(List *v,Label x) {
    if (v->size==v->capacity) {
        v->capacity=v->capacity?2*v->capacity:8;
        v->data=realloc(v->data,sizeof(Label)*v->capacity);
        if(!v->data) abort();
    }
    v->data[v->size++]=x;
}
static int dominates(Label x,Label y) {
    return x.spent<=y.spent && x.bombs<=y.bombs &&
           x.hate<=y.hate && x.shieldCount<=y.shieldCount;
}
// Each bucket holds labels of one monster subset in the current wall plan.
// Buckets are reused only after the whole plan is finished.
static int bucket[1u<<NM];
static List *pool;
static int used,capacity;
static List masks[NM+1];
static void insert(Label x) {
    int id=bucket[x.killed];
    if (!id) {
        id=++used;
        if (id>=capacity) {
            int old=capacity;
            capacity=old?2*old:256;
            pool=realloc(pool,sizeof(List)*capacity);
            if(!pool) abort();
            for(int i=old;i<capacity;i++) pool[i]=(List){0};
        }
        bucket[x.killed]=id;
        pool[id].size=0;
        append(&masks[pop(x.killed)],x);
    }
    List *v=&pool[id];
    for(int i=0;i<v->size;i++) if(dominates(v->data[i],x)) return;
    for(int i=v->size-1;i>=0;i--)
        if(dominates(x,v->data[i])) v->data[i]=v->data[--v->size];
    append(v,x);
}

// For each plan with <=3 walls keep all labels able to pay for one more dig.
// Encode its ascending list of indices in base 62, digits 1..61.
static List ready[62*62*62];
static int code(Bits w) {
    int key=0;
    while(w) key=62*key+1+take(&w);
    return key;
}
static long long plans,labels,finals,ties;
static int best[21];
static void process(Bits w,int n) {
    plans++; used=0;
    Reach base=extend(around[START],w,wall);
    if(!n) insert((Label){0});
    // Try every possible last wall. Test adjacency BEFORE opening it.
    for(Bits u=w;u;) {
        int i=take(&u);
        Bits prev=w^bit(i);
        List v=ready[code(prev)];
        Reach before=extend(around[START],prev,wall);
        for(int j=0;j<v.size;j++) {
            Label x=v.data[j];
            if(extend(before,x.killed,monster).walls&bit(i)) insert(x);
        }
    }
    List *save=n<4?&ready[code(w)]:NULL;
    for(int t=0;t<=NM;t++) {
        for(int j=0;j<masks[t].size;j++) {
            uint32_t k=masks[t].data[j].killed;
            List v=pool[bucket[k]]; // copy: pool may move, v.data stays fixed
            bucket[k]=0;
            Reach r=extend(base,k,monster);
            Bits x=r.items;
            int a=10+pop(x&kind[27]),d=10+pop(x&kind[28]),q=pop(x&kind[29]);
            int hp=income(x),nb=pop(x&kind[49]),np=pop(x&kind[47]);
            for(int l=0;l<v.size;l++) {
                Label s=v.data[l]; if(closed(w,r,s)) continue; labels++;
                Bits code=((Bits)k<<21)|((Bits)s.spent<<11)|(s.bombs<<8)|(s.hate<<2)|s.shieldCount;
                if(fwrite(&w,8,1,file)!=1||fwrite(&code,8,1,file)!=1)abort();
                if(k&bit(redIndex)) {
                    assert(a>=19);
                    int z=hp-s.spent-loss(229,a,d,10*q,0);
                    finals++;
                    if(z>best[a]) best[a]=z;
                    if(z>=13) {
                        ties++;
                        printf("score=%d W=%llx K=%x H=%d L=%d A=%d D=%d Q=%d\n",
                            z,(unsigned long long)w,k,hp,s.spent,a,d,q);
                    }
                }
                if(save && np>n) append(save,s);
                for(Bits f=r.enemies&~(Bits)k;f;) {
                    int i=take(&f),e=map[monster[i]];
                    Label y=s; y.killed|=bit(i);
                    if(e!=245 && s.bombs<nb) {
                        y.bombs++; insert(y); y.bombs--;
                    }
                    y.hate=(e==221?s.hate/2:s.hate)+2;
                    for(int b=s.shieldCount;b<=q;b++) {
                        y.spent=s.spent+loss(e,a,d,10*b,s.hate);
                        y.shieldCount=b;
                        if(y.spent<hp) insert(y);
                    }
                }
            }
        }
        masks[t].size=0;
    }
}
static void choose(Bits w,int start,int left,int n) {
    if(!left) {process(w,n);return;}
    for(int i=start;i<=NW-left;i++) choose(w|bit(i),i+1,left-1,n);
}
int main(void) {
    prepare();file=fopen("proof.bin","wb");if(!file)abort();
    for(int n=0;n<=4;n++) {
        plans=labels=finals=ties=0;
        best[19]=best[20]=-9999;
        choose(0,0,n,n);
        printf("digs=%d plans=%lld labels=%lld redCleared=%lld A19=%d A20=%d ge13=%lld\n",
            n,plans,labels,finals,best[19],best[20],ties);
        fflush(stdout);
        if(best[19]>13 || best[20]>13) return 1;
    }
    if(fclose(file))abort();return 0;
}
