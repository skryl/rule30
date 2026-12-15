import Rule30.DoubleTapeProbeTravel
import Rule30.DoubleTapeProbeMachine

/-! Choose an observation number without reading the marker position.
The lower inverse uses just the periodic background. Its whole output
is valid for every position at or beyond the scheduled observation.
The live sample launches both debits and can rejoin a feedback stream. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance
open Ruler Two.Feedback.Five Stride.Echo
set_option Elab.async false

def supply (p : Bool) (m : Nat) (y : Row) := FromRay.install (seed p) (-2) (duration m) y
def board (p : Bool) (m n : Nat) (y : Row) := row (supply p m y) p n
def Mounted (x : Row) (p : Bool) (m n : Nat) (y : Row) :=
  Stored x p n ∧ clearEast x=supply p m y

/-- A later marker is common to both inputs. If the switch is set,
the earlier marker at index m alone changes the sample. -/
def switch (p : Bool) (m : Nat) (y : Row) (b : Bool) : Row := fun j =>
  if j=index m ∧ b then board p m m y j else board p m (m+1) y j
def amount (m : Nat) (b : Bool) := if b then m else m+1

variable {x y : Row} {p b : Bool} {m n k : Nat} {r : Registers}

theorem board.ready (p : Bool) (m n : Nat) (y : Row) :
    Mounted (board p m n y) p m n y := by
  refine ⟨row.stored ..,?_⟩
  funext j
  by_cases lo : j< -2
  · rw [clearEast,if_pos (by omega),board,row,if_pos lo]
  rw [clearEast,board,supply,FromRay.high _ _ _ _ _ (by omega)]
  split
  · rw [row,if_neg lo,if_pos (by omega)]
  rw [seed,if_neg (by omega)]

theorem switch.single (p : Bool) (m : Nat) (y : Row) (j : Int) :
    switch p m y false j≠switch p m y true j ↔ j=index m := by
  by_cases e : j=index m
  · subst j
    have hi : 11≤index m := by unfold index;omega
    have ne : index m≠index (m+1) := by unfold index;omega
    simp only [switch,Bool.false_eq_true,and_false,if_false,and_true,if_true,board,row.tail _ _ _ _ hi,
      decide_eq_false ne,decide_eq_true rfl,Bool.xor_false,Bool.xor_true]
    cases stock 0 (index m-16) <;> decide
  simp [switch,e]

theorem switch.ready (p : Bool) (m : Nat) (y : Row) (b : Bool) :
    Mounted (switch p m y b) p m (amount m b) y := by
  cases b
  · rw [show switch p m y false=board p m (m+1) y by funext j;simp [switch]]
    exact board.ready p m (m+1) y
  rw [show amount m true=m by rfl]
  have a := board.ready p m m y
  have eq (j : Int) (lt : j≤index m+1) : switch p m y true j=board p m m y j := by
    by_cases e : j=index m
    · rw [switch,if_pos ⟨e,rfl⟩]
    rw [switch,if_neg (by simp [e]),board,board]
    by_cases hi : 11≤j
    · rw [row.tail _ _ _ _ hi,row.tail _ _ _ _ hi,decide_eq_false e,
        decide_eq_false (by unfold index at *;omega : j≠index (m+1))]
    simp only [row,if_pos (by omega : j<11)]
  have same (j : Int) (lt : j≤point (64*m)+1) :
      high (switch p m y true) j=high (board p m m y) j := by
    rw [high,high]
    split
    · rfl
    exact eq _ (by unfold index;unfold point at lt;omega)
  refine ⟨⟨?_,a.1.2.1,Stride.head ?_,?_⟩,?_⟩
  · intro i hi
    exact (eq _ (by unfold index;omega)).trans (a.1.1 i hi)
  · intro i hi
    exact (same _ (by omega)).trans (a.1.2.2.1.1 i hi)
  · intro j hj
    change j<point (64*m)-3 at hj
    exact (same j (by omega)).trans (a.1.2.2.2 j hj)
  rw [←a.2]
  funext j
  rw [clearEast,clearEast]
  split
  · exact eq _ (by unfold index;omega)
  rfl

theorem Mounted.atTime (h : Mounted x p m n y) (le : m≤n) :
    Down (frame x (duration m)) y ∧ Stored (frame x (duration m)) p (n-m) := by
  refine ⟨?_,h.1.advance le⟩
  intro j hi
  rw [shift,h.1.west le _ (Nat.le_refl _) _ (by omega),h.2,supply,
    FromRay.low _ _ _ _ _ (by omega),Int.add_sub_cancel]

theorem Mounted.send (h : Mounted x p m n (make y)) (le : m≤n) :
    let z := frame x (duration m)
    sample z=(p ^^ decide (m=n)) ∧
    Down (run z 404) y ∧ Mode (run z 404) (state (p ^^ decide (m=n))) := by
  obtain ⟨l,v⟩ := h.atTime le
  obtain ⟨a,b⟩ := v.probe
  simp only [show n-m=0 ↔ m=n by omega] at b
  have out := Probe.send (q:=false) l a
  rw [b] at out
  exact ⟨b,out⟩

def elapsed (m : Nat) (r : Registers) := duration m+404+r.period
def station (x : Row) (m : Nat) := shift x (duration m)

theorem station.arrive (x : Row) (m : Nat) : run (station x m) (duration m)=frame x (duration m) := by
  funext j
  have a := move x (duration m) (duration m)
  have e := congrFun a (j-↑(duration m))
  rw [frame,Int.sub_add_cancel,shift,Int.sub_add_cancel] at e
  exact e

theorem Mounted.arithmetic (h : Mounted x p m n (make (r.make y))) (le : m≤n) :
    let z := station x m
    let q := p ^^ decide (m=n)
    run z (duration m+11) 11=q ∧
    r.Trace (run z (duration m+404)) q ∧
    Down (run z (elapsed m r)) y ∧ Mode (run z (elapsed m r)) (closed (r.gate q)) := by
  obtain ⟨b,l,f⟩ := h.send le
  obtain ⟨a,u⟩ := Registers.send (r:=r) l f
  have out := a.output
  rw [a.result] at out
  dsimp only
  rw [elapsed,run_add _ (duration m+404),run_add,run_add _ (duration m) 404,station.arrive]
  exact ⟨b,a,u,out⟩

theorem board.stream (p : Bool) (le : m≤n) (r : Registers) (k : Nat) (s : Stream.Series) :
    let x := station (board p m n (make (r.make (Stream.tape k s 0)))) m
    Stream.Node k s 0 (run x (elapsed m r)) (r.gate (p ^^ decide (m=n))) :=
  ((board.ready p m n _).arithmetic (r:=r) le).2.2

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance
