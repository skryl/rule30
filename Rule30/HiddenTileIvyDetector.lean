import Rule30.HiddenTileIvyVeto

/-! A single vertical word. Compare two pairs of samples
101 ticks apart at offsets 0 and 13, followed by a long
interval with no further unequal comparison. -/
namespace Rule30.HiddenTile.Ivy
open Willow (Slot older)
open Rotor.Front.Pair.Compass (bit)

def pattern (a : Nat) := wave 2 (18+a)
def fires (r : Nat → Row) (s : Int) (t : Nat) :=
  ∀a,a≤42164 → r (t+a) s=pattern a
def jump (r : Nat → Row) (t : Nat) := r t probe≠r (t+101) probe
def anchor (k : Nat) := period*k+gate
def pulseAt (i : Slot) (t : Nat) :=
  t=5 ∨ t=7 ∨ t=9 ∨ t=10 ∨ t=18 ∨
  (t=31 ∧ older i=true) ∨ (t=65 ∧ older i=false) ∨ ((t=63 ∨ t=164) ∧ i=0)

variable {r : Nat → Row} {b : Nat → Slot} {t k : Nat}

theorem ordinary (i : Slot) (t : Nat) (l : 164<t) : wave i t=bit (17+10*↑t) := by
  have e : abnormal i t=false := by
    simp [abnormal,show t≠5 by omega,show t≠7 by omega,show t≠9 by omega,show t≠10 by omega,
      show t≠18 by omega,show t≠31 by omega,show t≠65 by omega,show t≠164 by omega]
  rw [wave,e,Bool.xor_false]

set_option maxHeartbeats 6000000 in
private theorem pulseList : ∀i : Slot,∀t : Fin 165,
    wave i t.val ≠ wave i (t.val+101) ↔ pulseAt i t.val := by
  unfold pulseAt
  decide +kernel

theorem jumpAt (i : Slot) (t : Nat) : wave i t≠wave i (t+101) ↔ pulseAt i t := by
  by_cases h : t≤164
  · exact pulseList i ⟨t,by omega⟩
  rw [ordinary i _ (by omega),ordinary i _ (by omega),bit.same (i:=17+10*↑t)
    (j:=17+10*↑(t+101:Nat)) (by omega)]
  exact iff_of_false (by simp) (by unfold pulseAt;omega)

theorem Signals.jumpAt (g : Signals r b) (k u : Nat) (l : u≤152899) :
    jump r (anchor k+u) ↔ pulseAt (b k) u := by
  rw [jump,anchor,Nat.add_assoc (period*k+gate),g k u (by unfold horizon;omega),
    g k (u+101) (by unfold horizon;omega)]
  exact Ivy.jumpAt _ _

theorem fires.jumps (h : fires r probe t) (a : Nat) (l : a≤42063) :
    jump r (t+a) ↔ a=0 ∨ a=13 := by
  rw [jump,Nat.add_assoc,h a (by omega),h _ (by omega),pattern,pattern,←Nat.add_assoc,jumpAt]
  have x : older 2=true := by decide
  simp [pulseAt,x,show (2:Slot)≠0 by decide]
  omega

theorem fires.quiet (h : fires r probe t) (u : Nat) (l : t+13<u) (v : u≤t+13+42050) :
    ¬jump r u := by
  rw [show u=t+(u-t) by omega,h.jumps _ (by omega)]
  omega

theorem Signals.tickFive (g : Signals r b) (k : Nat) : jump r (anchor k+5) :=
  (g.jumpAt k 5 (by decide)).mpr (Or.inl rfl)

theorem Signals.accepts (g : Signals r b) (h : older (b k)=true) :
    fires r probe (anchor k+18) := by
  intro a l
  rw [anchor,Nat.add_assoc,g k (18+a) (by unfold horizon;omega),pattern]
  have y : b k=2 ∨ b k=3 :=
    (by decide : ∀i : Slot,older i=true → i=2 ∨ i=3) _ h
  rcases y with y|y
  · rw [y]
  rw [y,wave,wave,abnormal,abnormal]
  rfl

end Rule30.HiddenTile.Ivy
