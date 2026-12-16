// High input equations as a tree of lower-weight sums multiplied by one variable.
// No division of equations: a term c*m is stored as x_i*(c*(m/x_i)).
// On return only the root of each tree is imposed as a relation.
#ifndef INLINE_PACK
#error "This variant expects packed Layer rows and unpacked intermediate rows"
#endif
static constexpr int TreeLow=36;
struct TreeNode168{
    bool root=false;
    Equation terms;
    vector<pair<int,int>> child; // variable, node number
    Row row; // before elimination in layer d or finalized coordinates afterwards
};
static vector<TreeNode168> nodes168;
static vector<vector<int>> schedule168;
static int make168(Equation&& eq,int d,bool root){
    int id=int(nodes168.size());
    nodes168.emplace_back();
    nodes168[id].root=root;
    schedule168[d].push_back(id);
    if(d<=TreeLow){
        nodes168[id].terms=move(eq);
    }else{
        array<Equation,MAX> parts;
        for(auto [m,c]:eq){
            int i=nv-1;
            while(i>0 && !(m/unit[i]&127))--i;
            assert(keyExponent(m,i)>0);
            parts[i].emplace_back(m-unit[i],c);
        }
        for(int i=0;i<nv;++i)if(!parts[i].empty()){
            int sub=make168(move(parts[i]),d-W[i],false);
            nodes168[id].child.emplace_back(i,sub);
        }
    }
    return id;
}
static void install168(int D){
    schedule168.resize(D+1);
    assert(nv==7 && W[0]==1 && W[6]==13 && prime==13);
    for(int d=TreeLow+1;d<=D;++d){
        for(auto& eq:given[d])make168(move(eq),d,true);
        given[d].clear();
    }
    maxInputWeight=TreeLow;
    cout<<"input nodes "<<nodes168.size()<<endl;
}
template<class F>
static void apply168(int d,const Layer& L,F impose){
    for(int id:schedule168[d]){
        auto& node=nodes168[id];
        Sum s(L.freeCount());
        for(auto [m,c]:node.terms){
            int t=L.get(m);assert(t!=missing);
            applyTerm(s,c,L,t);
        }
        for(auto [i,j]:node.child){
            const auto& P=all[d-W[i]];
            Row& a=nodes168[j].row;
            assert(a.size()<=P.keep.size());
            for(int k=0;k<int(a.size());k++)if(a[k]){
                int t=L.get(P.keep[k]+unit[i]);assert(t!=missing);
                applyTerm(s,a[k],L,t);
            }
            Row().swap(a);
        }
        if(node.root)impose(move(s));
        else node.row=pack(s);
    }
}
static void update168(int d,const Layer& final,const vector<int>& dst){
    for(int id:schedule168[d])if(!nodes168[id].root){
        Row& a=nodes168[id].row;
        assert(a.size()<=dst.size());
        Sum s(final.freeCount());
        for(int i=0;i<int(a.size());i++)if(a[i])applyTerm(s,a[i],final,dst[i]);
        a=pack(s);
    }
}
