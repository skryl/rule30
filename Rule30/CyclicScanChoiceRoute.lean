import Rule30.CyclicScanChoicePanel

/-! The first input changes the receiving lap. Its raw
control overrides the eastern data input, and otherwise that input
alone determines whether the stationary two-command loop ever stops. -/
namespace Rule30.CyclicScan.Choice
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
set_option Elab.async false

open CyclicScan.Canal (Room)

abbrev station := CyclicScan.Canal.base
abbrev portAt := CyclicScan.Canal.contact
open Meter (Trigger Active Released)

def atLink (s n : Nat) (b : Bool) := s + (delay b+129*(n-1))
def cycles (s n : Nat) (b : Bool) := (atLink s n b+117)/26
def offset (n : Nat) := station n+14
def call (y : Nat → Row) (s n : Nat) := y s (offset n)=true ∨ y s (portAt n)=false

structure Bridge (y : Nat → Row) (s n : Nat) (b : Bool) : Prop where
  room : Room s n
  far : 2≤n
  past : ∀ t<s, Lower (y t) 41 (11+t)
  face : Face (y s) (station n) b
  future : ∀ i, y (s+i)=run (y s) i

variable {s n t : Nat} {y : Nat → Row} {b : Bool}

theorem aligned (u : Room s n) (b : Bool) :
    atLink s n b+117=26*cycles s n b := by
  have := u.positive
  have := u.phase
  cases b <;> simp [cycles,atLink,delay] <;> omega

theorem advance (u : Room s n) : cycles s n false=cycles s n true+1 := by
  have p := aligned u false
  have q := aligned u true
  simp only [atLink,delay,Bool.false_eq_true,↓reduceIte] at p q
  omega

theorem Bridge.positive (h : Bridge y s n b) (g : call y s n) :
    Trigger y (cycles s n b) := by
  unfold call offset at g
  rw [h.face.real] at g
  have := h.far
  have p := h.face.transmit g (n-1) (by omega)
  rw [show station n-41*↑(n-1:Nat)=41 by unfold station CyclicScan.Canal.base;omega] at p
  apply Meter.triggered (m:=atLink s n b) _ _ _ (aligned h.room _)
  · intro t l
    by_cases e : t<s
    · exact h.past _ e
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt e)
    rw [h.future,←Nat.add_assoc]
    exact Coupler.rhythm (h.room.line h.face.1) _
      (fun i hi => p.1.2 i (by unfold atLink at l;omega))
  · rw [atLink,h.future];exact p.2
  intro i
  rw [atLink,Nat.add_assoc s,h.future,h.future,run_add]

theorem Bridge.negative (h : Bridge y s n b) (g : ¬call y s n) : Meter.Clear y := by
  unfold call offset at g
  rw [h.face.real] at g
  cases b
  · have z : CyclicScan.Canal.Linked y s n :=
      ⟨h.room,h.past,h.face.normal,h.future⟩
    apply z.negative
    cases e : y s (portAt n)
    · exact False.elim (g (.inr e))
    rfl
  exact False.elim (g (.inl rfl))

theorem Bridge.detect (h : Bridge y s n b) :
    (∃ t, Meter.alarm y t) ↔ call y s n := by
  constructor
  · rintro ⟨t,p⟩
    exact Classical.byContradiction (fun g => (h.negative g).active.2.2 _ p)
  intro g
  exact ⟨_,(h.positive g).release.2.2.2.2.2.1⟩

theorem Bridge.first (h : Bridge y s n b) (t : Nat) :
    CyclicScan.Canal.first y t ↔ call y s n ∧ t=26*cycles s n b+73 := by
  constructor
  · intro k
    have g := h.detect.mp ⟨_,k.1⟩
    obtain ⟨_,_,_,_,_,a,d⟩ := (h.positive g).release
    exact ⟨g,Nat.le_antisymm (Nat.le_of_not_gt (fun p => k.2 _ p a))
      (Nat.le_of_not_gt (fun p => d _ p k.1))⟩
  rintro ⟨g,rfl⟩
  obtain ⟨_,_,_,_,_,a,d⟩ := (h.positive g).release
  exact ⟨a,d⟩

end Rule30.CyclicScan.Choice
