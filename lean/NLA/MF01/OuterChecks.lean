import NLA.MF01.OuterMinors

/-! The projections of the actual columns agree with the tables in
the second-order identity. -/
namespace MF01.LastGate.ContactLift.Outer
open Digits13 Digits13.Form Digits13.Taylor

theorem checkLast : Check (scaled low) last := ⟨⟨82,34,3⟩,by decide +kernel⟩

theorem checkJ0 : Check (cross (cf lowJ) ec .fifth .skew) j0 :=
  ⟨⟨90,40,3⟩,by decide +kernel⟩
theorem checkQ0 : Check (cross ec qc .fifth .skew) q0 :=
  ⟨⟨180,80,5⟩,by decide +kernel⟩

theorem checkJ1 : Check (cross (cf lowJ) ec .skew .sixth) j1 :=
  ⟨⟨90,40,3⟩,by decide +kernel⟩
theorem checkQ1 : Check (cross ec qc .skew .sixth) q1 :=
  ⟨⟨180,80,5⟩,by decide +kernel⟩

theorem checkJ2 : Check (cross (cf lowJ) ec .sixth .fifth) j2 :=
  ⟨⟨90,40,3⟩,by decide +kernel⟩
theorem checkQ2 : Check (cross ec qc .sixth .fifth) q2 :=
  ⟨⟨180,80,5⟩,by decide +kernel⟩

end MF01.LastGate.ContactLift.Outer
