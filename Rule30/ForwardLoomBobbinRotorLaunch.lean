import Rule30.ForwardLoomBobbinRotorEnd

/-! Circuit-controlled entry into a recurring full-activity run.
The other branch begins at precisely the daughter of the doubly
switched rotor and reaches the empty tape 15025 commands later. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Rotor
open HiddenTile.Ivy.Fifo (Word line)
open Action (Gate)

def destination (v : Bool) := State.mk 0 (payload v v++back)
def ends := Exact.Ends.mk (destination false) (destination true)
def program (u : Word) (gs : List Gate) := Exact.install ends u gs
def entry (u : Word) (gs : List Gate) := Exact.start ends u gs

variable (u : Word) (gs : List Gate)

theorem launch :
    phase (entry u gs)=0 ∧
    line source (program u gs) (entry u gs)=daughter (Exact.outcome u gs) (Exact.outcome u gs) := by
  have a := Exact.launch ends u gs
  have e : ends.pick (Exact.outcome u gs)=destination (Exact.outcome u gs) := by
    cases Exact.outcome u gs <;> rfl
  rw [e] at a
  exact ⟨a.1,a.2.trans (layout _ _).2.2.2⟩

theorem continuation (k : Nat) :
    let b := Exact.outcome u gs
    line source (program u gs) (entry u gs+k)=line source (input b b) (170+k) := by
  let b := Exact.outcome u gs
  exact (Exact.after (launch u gs).1 (launch u gs).2 k).2.trans
    (Exact.after (by rfl : phase 170=0) (regenerate b b) k).2.symm

theorem ringing (h : Exact.outcome u gs=false) (k : Nat) :
    line source (program u gs) (entry u gs+k)=line source (seed 0) k := by
  have a := (launch u gs).2
  rw [h,regular.2] at a
  exact (Exact.after (launch u gs).1 a k).2

theorem decision (t : Nat) :
    line source (program u gs) t=[] ↔
      Exact.outcome u gs=true ∧ entry u gs+15025≤t := by
  have late (k : Nat) : line source (program u gs) (entry u gs+k)=[] ↔
      Exact.outcome u gs=true ∧ 15025≤k := by
    rw [continuation,exhaust]
    cases Exact.outcome u gs <;> simp <;> omega
  by_cases e : entry u gs≤t
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le e
    rw [late];exact and_congr Iff.rfl (by omega)
  refine iff_of_false (fun h=>?_) (by omega)
  have a := blank _ _ (entry u gs-t) h
  rw [Nat.add_sub_of_le (by omega : t≤entry u gs)] at a
  have b := late 0
  rw [Nat.add_zero] at b
  exact (by decide : ¬15025≤0) (b.mp a).2

theorem every :
    (∀k,line source (program u gs) (entry u gs+170*k)=seed 0) ↔ Exact.outcome u gs=false := by
  constructor
  · intro a
    cases b : Exact.outcome u gs
    · rfl
    have e := (decision u gs (entry u gs+170*90)).mpr ⟨b,by omega⟩
    rw [a] at e
    exact False.elim (survives 0 0 e)
  intro h k
  exact (ringing u gs h _).trans (repeatAt 0 k)

end Rule30.ForwardLoom.Bobbin.Fifo.Rotor
