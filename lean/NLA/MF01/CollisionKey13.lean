import NLA.MF01.CollisionIndex13

namespace MF01.Seven.Big
open Digits13.Weighted

set_option maxHeartbeats 560000 in
theorem key (b c d e f v B C D E F V : ℕ)
    (h : 119=2*b+3*c+4*d+5*e+6*f+7*v)
    (h' : 119=2*B+3*C+4*D+5*E+6*F+7*V)
    (he : c+39*d+778*e+47323*f+63897*v=C+39*D+778*E+47323*F+63897*V) :
    b=B ∧ c=C ∧ d=D ∧ e=E ∧ f=F ∧ v=V := by
  have hs := tested119
  unfold check119 at hs
  have h1 := h.trans (Nat.add_zero _).symm
  have h2 := h'.trans (Nat.add_zero _).symm
  have h3 : 0+(c+39*d+778*e+47323*f)+63897*v=0+(C+39*D+778*E+47323*F)+63897*V := by
    simpa only [zero_add] using he
  obtain ⟨p,q,x,y,s,k,hk,hp,hq,hxy,hv⟩ :=
    descend (by decide) hs h1 h2 h3 (by linarith only [Nat.zero_le b,Nat.zero_le c,Nat.zero_le d,Nat.zero_le e,Nat.zero_le f])
      (by linarith only [Nat.zero_le B,Nat.zero_le C,Nat.zero_le D,Nat.zero_le E,Nat.zero_le F])
  rw [← Nat.add_assoc x (c+39*d+778*e) (47323*f),← Nat.add_assoc y (C+39*D+778*E) (47323*F)] at hxy
  obtain ⟨p1,q1,x1,y1,s1,k1,hk1,hp1,hq1,hxy1,hf⟩ :=
    descend (by decide) hk hp hq hxy (by linarith only [Nat.zero_le b,Nat.zero_le c,Nat.zero_le d,Nat.zero_le e])
      (by linarith only [Nat.zero_le B,Nat.zero_le C,Nat.zero_le D,Nat.zero_le E])
  rw [← Nat.add_assoc x1 (c+39*d) (778*e),← Nat.add_assoc y1 (C+39*D) (778*E)] at hxy1
  obtain ⟨p2,q2,x2,y2,s2,k2,hk2,hp2,hq2,hxy2,he⟩ :=
    descend (by decide) hk1 hp1 hq1 hxy1 (by linarith only [Nat.zero_le b,Nat.zero_le c,Nat.zero_le d])
      (by linarith only [Nat.zero_le B,Nat.zero_le C,Nat.zero_le D])
  rw [← Nat.add_assoc x2 (c) (39*d),← Nat.add_assoc y2 (C) (39*D)] at hxy2
  obtain ⟨p3,q3,x3,y3,s3,k3,hk3,hp3,hq3,hxy3,hd⟩ :=
    descend (by decide) hk2 hp2 hq2 hxy2 (by linarith only [Nat.zero_le b,Nat.zero_le c])
      (by linarith only [Nat.zero_le B,Nat.zero_le C])
  obtain ⟨ok3,hc⟩ := bottom_sound hk3 hp3 hq3 hxy3
  obtain ⟨ok2,dd⟩ := hd ok3
  obtain ⟨ok1,ee⟩ := he ok2
  obtain ⟨ok0,ff⟩ := hf ok1
  have vv := (hv ok0).2
  rw [hc,dd,ee,ff,vv] at h
  have t := h.symm.trans h'
  clear * - t hc dd ee ff vv
  exact ⟨by omega,hc,dd,ee,ff,vv⟩

end MF01.Seven.Big
