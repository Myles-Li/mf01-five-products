import NLA.MF01.CrossLiftJet

open Polynomial
namespace MF01.LastGate.CrossLift
variable {R F : Type*} [CommRing R] [Field F] {ρ : R →+* F} {σ : R →+* R}

namespace Diff
variable (d : Diff ρ σ)

def tie (x : R) (u : Jet F) := u.val=ρ x ∧ d.has x u.var

lemma transfer : Transfer d.tie := by
  refine ⟨⟨(map_ofNat _ _).symm,d.const (map_ofNat σ _)⟩,?_,?_,?_⟩
  · intro a b c e h k
    exact ⟨by change c.val+e.val=_;rw [h.1,k.1,map_add],h.2.add k.2⟩
  · intro a b c e h k
    exact ⟨by change c.val-e.val=_;rw [h.1,k.1,map_sub],h.2.sub k.2⟩
  intro a b c e h k
  refine ⟨by change c.val*e.val=_;rw [h.1,k.1,map_mul],?_⟩
  change d.has _ (c.var*e.val+c.val*e.var)
  rw [h.1,k.1]
  exact h.2.mul k.2

lemma poly.ties {d : Diff ρ σ} {P : R[X]} {Q : F[X]} (h : d.poly P Q) :
    ∀ i, d.tie (P.coeff i) (jet (P.map ρ).coeff Q.coeff i) :=
  fun i => ⟨coeff_map _ _,h i⟩

lemma terminal {z g f : R} {H A M B : R[X]} {dP dM dB : F[X]}
    (h : ThickRows z g f H A M B)
    (hp : d.poly (gap z g f A M) dP) (hm : d.poly M dM) (hb : d.poly B dB) :
    vary (B.map ρ).coeff (M.map ρ).coeff ((gap z g f A M).map ρ).coeff
      dB.coeff dM.coeff dP.coeff=⟨0,0,0,0⟩ := by
  obtain ⟨h1,h2,h3,h4⟩ := d.transfer.eval hb.ties hm.ties hp.ties
  exact Four.ext (h1.2.zero h.first) (h2.2.zero h.second) (h3.2.zero (congrArg Prod.fst h.terminal))
    (h4.2.zero (congrArg Prod.snd h.terminal))

end Diff

namespace Jet
variable (a : F)

def blend (x : Jet F) (u : Jet F × Jet F) :=
  x.val=u.1.val ∧ x.val=u.2.val ∧ x.var=u.1.var+a*u.2.var

local instance : OfNat (Jet F × Jet F) 2 := ⟨(2,2)⟩

lemma transfer : Transfer (blend a) := by
  refine ⟨?_,?_,?_,?_⟩
  · exact ⟨rfl,rfl,by change (0:F)=0+a*0;ring⟩
  · intro x y u v h k
    exact ⟨congrArg₂ (·+·) h.1 k.1,congrArg₂ (·+·) h.2.1 k.2.1,by
      change x.var+y.var=u.1.var+v.1.var+a*(u.2.var+v.2.var)
      rw [h.2.2,k.2.2];ring⟩
  · intro x y u v h k
    exact ⟨congrArg₂ (·-·) h.1 k.1,congrArg₂ (·-·) h.2.1 k.2.1,by
      change x.var-y.var=u.1.var-v.1.var+a*(u.2.var-v.2.var)
      rw [h.2.2,k.2.2];ring⟩
  intro x y u v h k
  exact ⟨congrArg₂ (·*·) h.1 k.1,congrArg₂ (·*·) h.2.1 k.2.1,by
    change x.var*y.val+x.val*y.var=u.1.var*v.1.val+u.1.val*v.1.var+
      a*(u.2.var*v.2.val+u.2.val*v.2.var)
    rw [h.2.2,k.2.2,← h.1,← h.2.1,← k.1,← k.2.1];ring⟩

lemma blend_jet (p x y : ℕ → F) :
    ∀ i, blend a (jet p (fun j => x j+a*y j) i) (jet p x i,jet p y i) :=
  fun _ => ⟨rfl,rfl,rfl⟩

lemma mix (b m p u v w s t q : ℕ → F) :
    vary b m p (fun i => u i+a*s i) (fun i => v i+a*t i) (fun i => w i+a*q i)=
      let x := vary b m p u v w
      let y := vary b m p s t q
      ⟨x.fst+a*y.fst,x.snd+a*y.snd,x.left+a*y.left,x.right+a*y.right⟩ := by
  obtain ⟨h1,h2,h3,h4⟩ := (transfer a).eval
    (blend_jet a b u s) (blend_jet a m v t) (blend_jet a p w q)
  exact Four.ext h1.2.2 h2.2.2 h3.2.2 h4.2.2

end Jet
end MF01.LastGate.CrossLift
