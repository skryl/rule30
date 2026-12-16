import Rule30.MovingLinkRelay

/-! A terminal choice after the handoff. The receiver uses the same
fixed-site 01 test on every tick and on both routes. -/
namespace Rule30.MovingLink.Relay
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal

variable {x : Row} {d : Int} {early late : Bool}

theorem pins (d : Int) (a b : Bool) (j : Int) :
    lay d 3 (word a b) j =
      if j=d+28 then a else if j=d+93 then b else lay d 3 base j := by
  by_cases h : j≤d
  · rw [if_neg (by omega),if_neg (by omega),lay,lay,if_pos h,if_pos h]
  obtain ⟨i,rfl⟩ : ∃ i : Nat, j=d+1+↑i := ⟨(j-d-1).toNat,by omega⟩
  rw [upper,upper]
  split
  · have e : i=27 := by omega
    rw [e]
    cases a <;> cases b <;> decide +kernel
  split
  · have e : i=92 := by omega
    rw [e]
    cases a <;> cases b <;> decide +kernel
  have c : 27≠i := by omega
  have f : 92≠i := by omega
  cases a <;> cases b <;> simp only [word,Bool.false_eq_true,↓reduceIte,
    Nat.testBit_xor,Nat.testBit_two_pow,decide_eq_false c,decide_eq_false f,
    Nat.zero_testBit,Bool.xor_false]

theorem board (d : Int) (a b : Bool) :
    Loaded (lay d 3 (word a b)) d 239 (word a b) :=
  ⟨lower _ _ _,fun _ _ => (upper _ _ _ _).symm⟩

theorem returnAfter (h : Loaded x d 145 (payload true)) :
    trace x d 3 112 ∧ Pulse (run x 112) d :=
  h.fires (by decide) (by decide +kernel)

theorem lockAfter (h : Loaded x d 145 (payload false)) :
    trace x d 3 134 ∧ Locked (run x 134) d (3+134) :=
  h.rest (by decide) (by decide +kernel)

theorem newPulse (h : Loaded x d 239 (word false true)) :
    Pulse (run x 165) (d+41) := by
  rw [show 165=53+112 by decide,run_add]
  exact (returnAfter (handoff h).2).2

theorem newLock (h : Loaded x d 239 (word false false)) :
    Locked (run x 187) (d+41) (3+134) := by
  rw [show 187=53+134 by decide,run_add]
  exact (lockAfter (handoff h).2).2

theorem silent (h : Loaded x d 239 (word false false)) : Off x d := by
  obtain ⟨q,p⟩ := handoff h
  obtain ⟨a,u⟩ := lockAfter p
  exact hush q (a.off u.forever)

theorem priority (h : Loaded x d 239 (word early late)) (n : Nat) :
    if early || late then
      let t := (if early then 112 else 294)+129*n
      First x (d-41*↑n) t ∧ Pulse (run x t) (d-41*↑n)
    else Off x d := by
  cases early
  · cases late
    · exact silent h
    obtain ⟨q,p⟩ := handoff h
    obtain ⟨a,u⟩ := returnAfter p
    have r := pass q n a u
    rw [show 53+(112+129*(n+1))=294+129*n by omega] at r
    exact r
  obtain ⟨q,p⟩ := direct h
  exact deliver q p n

/-- Copy a late firing row and restore the last marker bit. -/
theorem changed (h : Loaded x d 145 (payload true)) :
    Loaded (veto x d) d 145 (payload true ^^^ 2^30) := by
  constructor
  · intro i
    rw [veto,if_neg (by omega),h.1]
  intro i l
  rw [veto]
  split
  · have e : i=30 := by omega
    rw [e]
    decide +kernel
  rw [Nat.testBit_xor,Nat.testBit_two_pow,decide_eq_false (by omega),Bool.xor_false,h.2 _ l]

theorem cancelled (h : Loaded x d 239 (word false true)) :
    let y := veto (run x 53) (d+41)
    Locked (run y 108) (d+41) (3+108) ∧ Off y (d+41) := by
  have p := changed (handoff h).2
  obtain ⟨g,u⟩ := p.rest (k:=108) (by decide) (by decide +kernel)
  exact ⟨u,g.off u.forever⟩

end Rule30.MovingLink.Relay
