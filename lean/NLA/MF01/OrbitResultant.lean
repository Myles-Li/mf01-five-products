import NLA.MF01.OrbitRows

/-! Check the identity R·invR ≡ 1 modulo the orbit eliminant. -/
open MF01.ParamCheck
namespace MF01.LastGate.Orbit
open Depressed.Extra
variable {F : Type*} [Field F] {x a b c d u v h : F}
  {ra rb rd ru rv rh : Record}

lemma det_read {rc : Record}
    (ha : Reads x ra a) (hb : Reads x rb b) (hc : Reads x rc c) (hd : Reads x rd d) :
    Reads x (detR ra rb rc rd) (a*d-b*c) :=
  sub_read (ha.times' hd) (hb.times' hc)

lemma resultant_read (ha : Reads x ra a) (hd : Reads x rd d) (hu : Reads x ru u)
    (hb : Reads x rb b) (hh : Reads x rh h) (hv : Reads x rv v) :
    Reads x (resultantR ra rd ru rb rh rv)
      ((a*v-u*b)^2-4*(a*h-d*b)*(d*v-u*h)) := by
  have h1 := det_read ha hu hb hv
  have h2 := det_read ha hd hb hh
  have h3 := det_read hd hu hh hv
  have he := sub_read (h1.times' h1) ((h2.times' h3).scale' 4)
  rw [← sq,Int.cast_ofNat,← mul_assoc 4] at he
  exact he

variable {β j e q y : ℕ → F} {rβ rj re rq ry : ℕ → Record}

lemma rem_read (hb : Agrees x rβ β) (ha : Agrees x ry y) (i : ℕ) :
    Reads x (remR rβ ry i) (y i-y 8*β i) :=
  sub_read (ha i) ((ha 8).times' (hb i))

lemma cross_read (hc : Reads x (raw C) c) (hb : Agrees x rβ β) (ha : Agrees x ry y) :
    Reads x (crossR rβ ry) (y 3-y 8*β 3-c*(y 6-y 8*β 6)) :=
  sub_read (rem_read hb ha 3) (hc.times' (rem_read hb ha 6))

lemma select_read (hc : Reads x (raw C) c) (hb : Agrees x rβ β)
    (hj : Agrees x rj j) (he : Agrees x re e) (hq : Agrees x rq q) :
    Reads x (selectedR rβ rj re rq)
      (resultant2 (select c β j e q).1 (select c β j e q).2) :=
  resultant_read (rem_read hb hj 5) (rem_read hb he 5) (rem_read hb hq 5)
    (cross_read hc hb hj) (cross_read hc hb he) (cross_read hc hb hq)

variable [CharP F 13]

lemma final_read (hx : val x B=0) :
    Reads x finalR (R (poly x) (val x L)) := by
  have hs := agrees_S hx
  have hb := agrees_B hx
  have hl := agrees_L hx
  have hc : Reads x (raw C) ((poly x).coeff 3) := by
    rw [poly_third]
    exact lit x radix C
  exact select_read hc hb (fun i => sub_read (hb.conv hb i) (hs i))
    (fun i => sub_read (hs.conv hs i) (hb.conv hl i)) (hl.conv hl)

theorem inverse_R (hx : val x B=0) : R (poly x) (val x L)*val x invR=1 := by
  have he := verified hx ((final_read hx).times' (lit x radix invR)) okR
  change _=val x [1] at he
  simpa only [val,Int.cast_one,mul_zero,add_zero] using he

end MF01.LastGate.Orbit
