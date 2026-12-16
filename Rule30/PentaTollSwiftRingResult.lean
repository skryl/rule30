import Rule30.PentaTollSwiftRingSetup
import Rule30.PentaTollSwiftRingOrder
import Rule30.PentaTollSwiftRingAlarm

/-! On this fixed installation all four inputs produce two raw
alarm pulses per eight turns. The XOR report at a stationary
site is a pair of pulses one turn apart. No clock origin, external
copying, or alteration of an orbit is required. -/
namespace Rule30.Penta.Toll.Swift.Ring
open Rule30.HiddenTile.Holly.Home (period)
set_option Elab.async false

/-- Two instances of the same 39-tap detector at site −5590. -/
def report (x : Row) (t : Nat) := sparse (run x) t ∧ sparse (run x) (t+period)

variable {x : Row} {a b : Bool}
namespace Input
variable (h : Input x a b)
include h

theorem count (j i : Nat) (l : i<8) :
    sparse (run x) (bell (8*j+i)) ↔ i=first a b ∨ i=(first a b+gap a b)%8 := by
  rw [h.taps]
  constructor
  · rintro ⟨k,e,m⟩
    have z : k=8*j+i := by unfold bell anchor period at e;omega
    rwa [hits,z,show (8*j+i)%8=i by omega] at m
  intro e
  exact ⟨_,rfl,by rwa [hits,show (8*j+i)%8=i by omega]⟩

theorem frequent (n : Nat) : ∃t,n≤t ∧ plate.fires (run x t) := by
  refine ⟨bell (8*n+first a b),by unfold bell anchor period;omega,?_⟩
  rw [h.plateAt,h.count _ _ (two a b).1]
  exact .inl rfl

theorem timed (t : Nat) :
    report x t ↔ a≠b ∧ ∃k,t=bell k ∧ k%8=first a b := by
  have g := h.intervals t 1 (by decide) (by decide)
  have f : 1=gap a b ↔ a≠b := by cases a <;> cases b <;> decide
  rw [Nat.mul_one,f] at g
  exact g

theorem accepts :
    ((∃t,report x t) ↔ a≠b) ∧ ((∀n,∃t,n≤t ∧ report x t) ↔ a≠b) := by
  have often (e : a≠b) (n : Nat) : ∃t,n≤t ∧ report x t := by
    have z := (two a b).1
    exact ⟨bell (8*n+first a b),by unfold bell anchor period;omega,
      (h.timed _).mpr ⟨e,_,rfl,by omega⟩⟩
  constructor
  · constructor
    · rintro ⟨t,r⟩
      exact ((h.timed t).mp r).1
    intro e
    obtain ⟨t,_,r⟩ := often e 0
    exact ⟨t,r⟩
  refine ⟨?_,often⟩
  intro f
  obtain ⟨t,_,r⟩ := f 0
  exact ((h.timed t).mp r).1

end Input

theorem autonomous (east : Period) (a b : Bool) :
    let x := (board east).row (word a b)
    x 220=a ∧ register x 0=a ∧ register x 1=b ∧
    (∀j,register x (j+2)=taps x (contact j)) ∧
    (∀k,¬Active k → taps x k=false) ∧ FIFO x a b ∧
    (∀t,plate.fires (run x t) ↔ sparse (run x) t) ∧
    (∀n,∃t,n≤t ∧ plate.fires (run x t)) ∧
    ((∃t,report x t) ↔ a≠b) ∧ ((∀n,∃t,n≤t ∧ report x t) ↔ a≠b) := by
  have h := installed east a b
  exact ⟨h.read,h.receives 0,h.receives 1,h.returnBit,h.dark,h.fifo,h.plateAt,h.frequent,h.accepts⟩

end Rule30.Penta.Toll.Swift.Ring
