# Enumerate nonabelian quotient supports in the order-eight induction.
if LoadPackage("smallgrp") <> true then Error("SmallGrp required"); fi;
ExploreEight := function(m)
    local id,k,aut,cl,tau,p,e,pts,t,perms,g,orb,sub,u,d,s,
          stats,valid,i,j,x,admissible;
    stats := [0,0,0]; admissible := [];
    for id in [1..NumberSmallGroups(m)] do
        k := SmallGroup(m,id);
        if Exponent(k)>8 then continue; fi;
        aut := AutomorphismGroup(k); pts := Elements(k); e := One(k);
        for cl in ConjugacyClasses(aut) do
            tau := Representative(cl);
            if 8 mod Order(tau) <> 0 or (IsAbelian(k) and Order(tau)=1) then continue; fi;
            p := List([0..7],i->List(pts,x->Image(tau^i,x)));
            if not ForAll([0..7],i->ForAll([1..m],j->
                   Product([0..7],t->p[(i*t) mod 8+1][j])=e)) then continue; fi;
            stats[1] := stats[1]+1;
            perms := [PermList(List(pts,x->Position(pts,Image(tau,x))))];
            for g in GeneratorsOfGroup(k) do
                Add(perms,PermList(List(pts,x->Position(pts,g*x*Image(tau^3,g^-1)))));
            od;
            orb := Orbits(Group(perms),[1..m]);
            for sub in Combinations(orb) do
                u := Union(Concatenation([[]],sub));
                if Length(u) <> (m/2 - QuoInt(m,16)) then continue; fi;
                stats[2] := stats[2]+1;
                d := Set(Concatenation(List(u,i->List(u,j->pts[i]*pts[j]^-1))));
                s := Set(Concatenation(List(u,i->List(u,j->pts[i]*p[4][j]))));
                if m=4 then valid := Length(s)=3 or Length(d)=3;
                else valid := Length(s)=2*Length(u)-1 and Length(d)=2*Length(u)-1; fi;
                if valid then
                    stats[3] := stats[3]+1;
                    Add(admissible,[id,List(pts,x->Position(pts,Image(tau,x))),u]);
                fi;
            od;
        od;
    od;
    Print("M=",m," actions, invariant supports, admissible: ",stats,"\n");
    if Length(admissible)>0 then Error("admissible nonabelian support",admissible); fi;
    return admissible;
end;
for m in [4,8,16] do ExploreEight(m); od;
QUIT;
