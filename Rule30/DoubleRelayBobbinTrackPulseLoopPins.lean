import Rule30.DoubleRelayBobbinTrackPulseLoopSeed

/-! The final site-two value in the 46-cell forward cone
supplies the third completion flag. -/
namespace Rule30.DoubleRelay.Bobbin.Track.PulseGap.Loop
open Plan Packet
open Rule30.Plan.Packed (join)
set_option Elab.async false

def advance (t v : Nat) :=
  Rule30.Plan.Packed.update 1 (join 1 1 ((plan false).clock t).toNat v)

def coil (a b c : Bool) : Nat → Nat
  | 0 => word a
  | i+1 => Carrier.issued (advance i (coil a b c i)) (request (i+1)) b c

variable {x : Row} {n v t : Nat} {a : Bool}

theorem tick (g : Has x 1 n v) (e : x 0=(plan false).clock t) :
    Has (step x) 1 (n-1) (advance t v) := by
  by_cases a : n=0
  · intro i l
    omega
  have z : Has x 0 1 ((plan false).clock t).toNat := by
    intro i l
    rw [show i=0 by omega,Int.natCast_zero,Int.zero_add,e]
    cases (plan false).clock t <;> rfl
  exact (z.append g).after 1 (by omega)

theorem known (h : Seed a x) (b c : Bool) (t : Nat) (l : t≤46) :
    Has (branch x b c t) 1 (46-t) (coil a b c t) := by
  induction t with
  | zero => exact h.2
  | succ t ih =>
    have d := ((follows x b c).actual h.1 t).center
    exact Carrier.applied (tick (ih (by omega)) d) (request (t+1)) b c

theorem before (h : Seed a x) (b c : Bool) (t : Nat) (l : t<43) :
    (advance t (coil a b c t)).testBit 2=step (branch x b c t) 3 := by
  have d := ((follows x b c).actual h.1 t).center
  exact tick (known h b c t (by omega)) d 2 (by omega)

set_option maxHeartbeats 2000000 in
theorem chart : ∀a b c : Bool,
    (advance 1 (coil a b c 1)).testBit 2=a ∧
    (advance 19 (coil a b c 19)).testBit 2=(!b) ∧
    (coil a b c 38).testBit 2=(!c) ∧
    (coil a b c 8).testBit 1=(!b) ∧
    (coil a b c 26).testBit 1=(!c || (a ^^ b)) ∧
    (coil a b c 44).testBit 1=(c || (a == b)) := by
  decide +kernel

theorem pins (h : Seed a x) (b c : Bool) :
    let X := branch x b c
    step (X 1) 3=a ∧ step (X 19) 3=(!b) ∧ X 38 3=(!c) := by
  obtain ⟨l,r,s,_⟩ := chart a b c
  exact ⟨(before h b c 1 (by decide)).symm.trans l,
    (before h b c 19 (by decide)).symm.trans r,
    (known h b c 38 (by decide) 2 (by decide)).symm.trans s⟩

theorem readout (h : Seed a x) (b c : Bool) :
    let X := branch x b c
    X 3 2=b ∧ X 21 2=c ∧ X 39 2=(!c) ∧
    X 8 2=(!b) ∧ X 26 2=(!c || (a ^^ b)) ∧ X 44 2=(c || (a == b)) := by
  obtain ⟨_,_,_,l,r,s⟩ := chart a b c
  have f := follows x b c
  exact ⟨f.pin h.1 (ask false 0),f.pin h.1 (ask false 1),
    (f.pin h.1 (ask false 2)).trans (pins h b c).2.2,
    (known h b c 8 (by decide) 1 (by decide)).symm.trans l,
    (known h b c 26 (by decide) 1 (by decide)).symm.trans r,
    (known h b c 44 (by decide) 1 (by decide)).symm.trans s⟩

end Rule30.DoubleRelay.Bobbin.Track.PulseGap.Loop
