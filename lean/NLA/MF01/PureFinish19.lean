import NLA.MF01.PureOuter19
import NLA.MF01.PureInner19

/-! Both finite systems are impossible. -/

open Polynomial IsLocalRing
namespace MF01.Hermite19.Pure.Series
open Terms19 Terms19.ColPack Terms19.ColPack.Expr

variable {F : Type*} [Field F] (p : Point F)

namespace Outside

noncomputable def poly := window (p.y^2) p.a (p.w^2) (applyAt p quart)
  (fun i => applyAt p amp * p.z^i)

lemma model : describes p arrays.h (poly p) := by
  intro i hi
  change applyAt p (h i) = _
  rw [poly,window_coeff _ _ _ _ _ (by omega)]
  have : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨
      i=9 ∨ i=10 ∨ i=11 ∨ i=12 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    norm_num [h,entry,initial,List.getD,block,scale,applyAt,ColPack.read,mon,unit] <;> ring

variable [CharP F 19]

lemma vanish (h6 : applyAt p (rows 6)=0)
    (hj : applyAt p J=0) (hr : applyAt p R=0) (hs : applyAt p S=0) :
    p.y=0 ∧ p.a=0 ∧ p.w=0 := by
  have hx := cert_sound p xcheck
  have hy := cert_sound p ycheck
  have hw := cert_sound p rcheck
  simp only [xsum,ysum,rsum,eval_plus,eval_prod,h6,hj,hr,hs,zero_mul,add_zero] at hx hy hw
  simp [xgoal,ygoal,rgoal,applyAt,ColPack.read,mon] at hx hy hw
  exact ⟨eq_zero_of_pow_eq_zero hx.symm,eq_zero_of_pow_eq_zero hy.symm,
    eq_zero_of_pow_eq_zero hw.symm⟩

lemma eliminate (q A : F)
    (he : Equations (window (p.y^2) p.a (p.w^2) q (fun i => A*p.z^i)) 0) :
    p.y=0 ∧ p.a=0 ∧ p.w=0 ∧ q=0 ∧ A=0 := by
  have tables := (Arrays.sound p arrays_ok (model p)).2
  change ∀ i, i≤12 → applyAt p (rows i)=row (poly p) 0 i at tables
  have h4 : row (poly p) 0 4=0 := by rw [← tables _ (by decide)];rfl
  have h5 : row (poly p) 0 5=0 := by rw [← tables _ (by decide)];rfl
  have hq := solve_q _ _ _ _ _ _ _ _ _ he.left h4
  subst q
  have ha := solve_a _ _ _ _ _ _ _ he.next h5
  subst A
  change Equations (poly p) (applyAt p arrays.d) at he
  have h6 : applyAt p (rows 6)=0 := (tables _ (by decide)).trans he.third
  obtain ⟨hj,hr,hs⟩ := Tail.sound p arrays_ok tail_ok (model p) he
  obtain ⟨hl,hy,hw⟩ := vanish p h6 hj hr hs
  refine ⟨hl,hy,hw,?_,?_⟩ <;> simp [quart,amp,applyAt,ColPack.read,mon,hl,hy,hw]

end Outside

namespace Inside

noncomputable def poly := window (p.y^2) p.a (p.w^2) (applyAt p quart)
  (fun i => if i=7 then p.z^12 else 0)

lemma model : describes p arrays.h (poly p) := by
  intro i hi
  change applyAt p (h i) = _
  rw [poly,window_coeff _ _ _ _ _ (by omega)]
  have : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨
      i=9 ∨ i=10 ∨ i=11 ∨ i=12 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    norm_num [h,entry,initial,List.getD,block,applyAt,ColPack.read,mon]
  ring

variable [CharP F 19]

lemma vanish (h5 : applyAt p (rows 5)=0)
    (hj : applyAt p J=0) (hr : applyAt p R=0) (hs : applyAt p S=0) :
    p.y=0 ∧ p.a=0 ∧ p.w=0 ∧ p.z^12=0 := by
  have hx := cert_sound p xcheck
  have hy := cert_sound p ycheck
  have hw := cert_sound p rcheck
  simp only [xsum,ysum,rsum,eval_plus,eval_prod,h5,hj,hr,zero_mul,add_zero] at hx hy hw
  simp [xgoal,ygoal,rgoal,applyAt,ColPack.read,mon] at hx hy hw
  have hl := eq_zero_of_pow_eq_zero hx.symm
  have ha := eq_zero_of_pow_eq_zero hy.symm
  have hr' := eq_zero_of_pow_eq_zero hw.symm
  refine ⟨hl,ha,hr',?_⟩
  have hv : (7:F) ≠ 0 := by exact_mod_cast cast19_ne (F:=F) 7 (by decide)
  have hu : p.z^12*7=0 := by simpa [S,applyAt,ColPack.read,mon,hl,ha,hr'] using hs
  exact (mul_eq_zero.mp hu).resolve_right hv

lemma eliminate (q D : F)
    (he : Equations (window (p.y^2) p.a (p.w^2) q (fun i => if i=7 then p.z^12 else 0)) D) :
    p.y=0 ∧ p.a=0 ∧ p.w=0 ∧ q=0 ∧ p.z^12=0 ∧ D=0 := by
  have tables := (Arrays.sound p arrays_ok (model p)).2
  change ∀ i, i≤12 → applyAt p (rows i)=row (poly p) (applyAt p delta) i at tables
  have h4 : row (poly p) (applyAt p delta) 4=0 := by rw [← tables _ (by decide)];rfl
  have h6 : row (poly p) (applyAt p delta) 6=0 := by rw [← tables _ (by decide)];rfl
  have hq := solve_q _ _ _ _ _ _ _ _ _ he.left h4
  subst q
  have hd := solve_D _ (window_zero _ _ _ _ _) _ _ he.third h6
  subst D
  change Equations (poly p) (applyAt p arrays.d) at he
  have h5 : applyAt p (rows 5)=0 := (tables _ (by decide)).trans he.next
  obtain ⟨hj,hr,hs⟩ := Tail.sound p arrays_ok tail_ok (model p) he
  obtain ⟨hl,hy,hw,hu⟩ := vanish p h5 hj hr hs
  refine ⟨hl,hy,hw,?_,hu,?_⟩ <;> simp [quart,delta,applyAt,ColPack.read,mon,hl,hy,hw]

end Inside

variable {V : ValuationSubring K} [CharP (ResidueField V) 19]

theorem no_outer : ¬Outer (ResidueField V) := by
  rintro ⟨x,y,r,q,A,v,hn,he⟩
  obtain ⟨l,rfl⟩ := residue_power x (n:=2) (by decide)
  obtain ⟨w,rfl⟩ := residue_power r (n:=2) (by decide)
  obtain ⟨hl,hy,hw,hq,ha⟩ := Outside.eliminate ⟨l,v,w,y,0⟩ q A he
  change l=0 at hl
  change y=0 at hy
  change w=0 at hw
  simp [hl,hy,hw,hq,ha] at hn

theorem no_inner : ¬Inner (ResidueField V) := by
  rintro ⟨x,y,r,q,U,D,hn,he⟩
  obtain ⟨l,rfl⟩ := residue_power x (n:=2) (by decide)
  obtain ⟨w,rfl⟩ := residue_power r (n:=2) (by decide)
  obtain ⟨v,rfl⟩ := residue_power U (n:=12) (by decide)
  obtain ⟨hl,hy,hw,hq,hu,hd⟩ := Inside.eliminate ⟨l,v,w,y,0⟩ q D he
  change l=0 at hl
  change y=0 at hy
  change w=0 at hw
  change v^12=0 at hu
  simp [hl,hy,hw,hq,hu,hd] at hn

end MF01.Hermite19.Pure.Series
