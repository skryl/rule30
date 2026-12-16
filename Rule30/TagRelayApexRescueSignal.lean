import Rule30.TagRelayApexRescueClock
import Rule30.TagRelayApexFeedback

/-! A fixed two-site aperture reports all genuine flags. In
particular a fully erased flag can be recognized after the
intervention, even when the next control state changes. -/
namespace Rule30.TagRelay.Apex.Rescue
open HiddenTile.Holly.Home.Sixteen (Nibble)
open Guardian (Mode)
open Sustain (arriving)
open Fixed (tone baseline)

def signal (m : Nat) (v : Nat → Row) (t : Nat) :=
  clock m v t ∧ (v (t+2075) (-871)=false ∨ v (t+2104) sensor=false)

/-- Use the same clock and two cells to distinguish all three cases.
The output is absent on an ordinary launch or outside a visit start. -/
def classify (m : Nat) (v : Nat → Row) (t : Nat) (a : Mode) :=
  signal m v t ∧
    (if v (t+2104) sensor then
      (if v (t+2115) sensor then Mode.pass else Mode.blank)
    else Mode.nick)=a

variable {i : Nibble} {a : Mode} {v : Nat → Row} {base m t : Nat}

theorem nick_iff (i : Nibble) (a : Mode) :
    (if arriving i a=5 ∧ decide (a=.nick)=true then Loss.missed 2104
      else tone (arriving i a) 2104)=false ↔ i=5 ∧ a=.nick :=
  by cases a <;> decide +revert +kernel

theorem pass_iff (i : Nibble) (a : Mode) :
    (if arriving i a=5 ∧ decide (a=.nick)=true then Loss.missed 2115
      else tone (arriving i a) 2115)=true ↔ i=5 ∧ a=.pass :=
  by cases a <;> decide +revert +kernel

theorem report (c : clock m v (base+t) ↔ t=0)
    (w : v (base+2075) (-871)=false ↔ i=5 ∧ a≠.nick)
    (u : v (base+2104) sensor=false ↔ i=5 ∧ a=.nick) :
    signal m v (base+t) ↔ t=0 ∧ i=5 := by
  rw [signal,c]
  constructor
  · rintro ⟨rfl,h⟩
    rw [Nat.add_zero,w,u] at h
    exact ⟨rfl,h.elim And.left And.left⟩
  rintro ⟨rfl,rfl⟩
  rw [Nat.add_zero,w,u]
  cases a <;> simp

theorem diagnosis (c : clock m v (base+t) ↔ t=0)
    (w : v (base+2075) (-871)=false ↔ i=5 ∧ a≠.nick)
    (u : v (base+2104) sensor=false ↔ i=5 ∧ a=.nick)
    (r : v (base+2115) sensor=true ↔ i=5 ∧ a=.pass) (b : Mode) :
    classify m v (base+t) b ↔ t=0 ∧ i=5 ∧ a=b := by
  rw [classify,report c w u]
  have h (s : Bool) : s=true ↔ ¬s=false := by cases s <;> decide
  constructor
  · rintro ⟨⟨rfl,rfl⟩,p⟩
    simp only [Nat.add_zero,h (v (base+2104) sensor),u,r] at p
    cases a <;> simp_all
  rintro ⟨rfl,rfl,rfl⟩
  simp only [Nat.add_zero,h (v (base+2104) sensor),u,r]
  cases a <;> simp

end Rule30.TagRelay.Apex.Rescue
