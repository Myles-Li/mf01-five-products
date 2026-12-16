// Final pass only, h1=1. Store the true first-degree border rules.
static bool collect168=false;
static ofstream output168;
static void save168(int d,const Layer& tags,const Layer& final,const vector<int>& dst){
    if(!collect168)return;
    assert(!divideIndex);
    output168<<d<<" "<<final.keep.size()<<" "<<tags.keep.size()-final.keep.size()<<"\n";
    for(auto m:final.keep)output168<<m<<"\n";
    for(int j=0;j<int(tags.keep.size());++j)if(dst[j]<0){
        const auto& coeff=final.rep(dst[j]);
#ifdef INLINE_PACK
        int size=2*int(coeff.size());
        if(size && !coeff13(coeff,size-1))--size;
        output168<<tags.keep[j]<<" "<<size;
        for(int k=0;k<size;k++)output168<<" "<<coeff13(coeff,k);
#else
        output168<<tags.keep[j]<<" "<<coeff.size();
        for(auto c:coeff)output168<<" "<<int(c);
#endif
        output168<<"\n";
    }
    assert(output168);
}
