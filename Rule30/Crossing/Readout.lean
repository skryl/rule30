import Rule30.Crossing.Deliver

namespace Rule30.PhaseReader.Memory.Route.Transfer
open Packet Plan.Packed Routing Strip
open Cycle (Phase Mark Ready Recorded field)

private theorem linked {z : Row} {s : Bool} (h : Ready z (mark s)) :
    z 4 = s ∧ Cycle.write z 4 = !s := by
  have p := h.2.data.2
  have a := h.write.2 4 (by cases s <;> decide)
  exact ⟨p.trans (by cases s <;> rfl),a.symm.trans (by cases s <;> rfl)⟩

/-- The three diagnostics independently toggle the sender, the
recipient's high write, and the recipient's low write. -/
theorem causal (u v a b c : Bool) (k : Nat) :
    let z := seed u v
    let s := select u v a b c
    let y := Cycle.stride (last z a b c) (3*k)
    first z 8 = !v ∧ second z a 4 = (!v ^^ a) ∧
      third z a b 0 = (u ^^ (!v ^^ a ^^ b)) ∧
      y 4 = s ∧ Cycle.write y 4 = !s := by
  have p := (writes (loaded u v).1 a b).2.2.2.2
  have h := (deliver u v a b c).all (3*k)
  rw [Cycle.phase_return] at h
  exact ⟨p.1,p.2.1,p.2.2,linked h⟩

theorem physical (u v : Bool) :
    let z := seed u v
    run z 5 13 = !v ∧ run z 8 12 = !v ∧
    run z 11 11 = (u ^^ !v) ∧ run z 31 (-1) = (u || v) ∧
    run z 35 (-3) = !(u || v) := by
  let z := seed u v
  have p := (writes (loaded u v).1 false false).2.2.2.2
  have eq (x : Row) (i : Int) : change x i false = x := by funext j;simp [change]
  rw [third,second,first,eq,eq,← combine,← combine] at p
  obtain ⟨a,b⟩ := linked (automatic u v)
  rw [Cycle.write_eq,Connect.local_eq,← combine,atSite,atSite,front] at b
  simp only [Bool.xor_false] at p
  exact ⟨p.1,p.2.1,p.2.2,a,b⟩

end Rule30.PhaseReader.Memory.Route.Transfer
