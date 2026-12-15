import Rule30.ForwardLoomBendWheelClock

/-! Cyclic tags with continuously regenerated input. A lost
admission in any copy turn changes the future queue, while all
instructions and the waiting item survive. -/
namespace Rule30.ForwardLoom.Bend.Wheel
open HiddenTile
open HiddenTile.Ivy.Fifo (Fits feed table stateAt)
open HiddenTile.Willow (pair newer older)
open HiddenTile.Twig (state)
open Intake (listen setup)
open CTS (Program)

def read (x : Row) (k : Nat) := Ivy.Fifo.tape (pair (head x k) (waiting x k))
def Loaded (x : Row) (u : Nat) (p : Program) (w : List Bool) :=
  Started x u (feed p) (Twig.input w)

variable {x : Row} {u n m k : Nat} {p : Program} {w : List Bool}

theorem Loaded.all (g : Loaded x u p w) (h : Fits p w) (k : Nat) :
    read (run x u) k=Ivy.Fifo.line p w k := by
  rw [read,head,waiting,(g.1.stored k).1,(g.1.stored k).2,
    Twig.pair.restore,stateAt h,h k]

theorem Loaded.action (g : Loaded x u p w) (h : Fits p w) (k : Nat) :
    let z := run x u
    read z (k+1)=(read z k).tail ++ (if child z k then table p k else []) := by
  have c : child (run x u) k=(Ivy.Fifo.line p w k).head?.getD false := by
    rw [(g.1.raw k).2,head,(g.1.stored k).1,stateAt h,(h k).head]
  dsimp only
  rw [c,g.all h,g.all h,Ivy.Fifo.tick]
  cases Ivy.Fifo.line p w k with
  | nil => rfl
  | cons a b => cases a <;> simp [Ivy.Fifo.takeOne]

theorem Loaded.report (g : Loaded x u p w) (h : Fits p w) (t : Nat) :
    listen (run x) t ↔ ∃k,t=u+period*k+24616 ∧ Ivy.Fifo.line p w k=[] := by
  rw [Started.report g]
  apply exists_congr
  intro k
  rw [stateAt h,(h k).empty]

theorem Loaded.halts (g : Loaded x u p w) (h : Fits p w) :
    (∃t,listen (run x) t) ↔ Halts CTS.next CTS.halted (CTS.initial p w) := by
  constructor
  · rintro ⟨t,a⟩
    obtain ⟨k,_,e⟩ := (g.report h _).mp a
    exact ⟨k,e⟩
  rintro ⟨k,e⟩
  exact ⟨_,(g.report h _).mpr ⟨k,rfl,e⟩⟩

theorem loaded (n : Nat) (q b : Bool) (p : Program) :
    Loaded (board n q b (feed p)) (setup n) p (Ivy.Fifo.tape (pair q b)) := by
  rw [Loaded,Ivy.Fifo.tape.round]
  exact launch n q _ b

namespace Reserve
open HiddenTile.Ivy.Fifo.Reserve

theorem good (g : Loaded x u (program m) [true,true]) :
    Ivy.Cyclic (run x) u (period*(m+2)) ∧ ∀t,¬listen (run x) t := by
  refine ⟨?_,fun t e => runs m ((g.halts (longUnary m).fits).mp ⟨t,e⟩)⟩
  have c := g.1.periodic (Ivy.Fifo.cyclic (program m)) (by
    intro k
    rw [stateAt (longUnary m).fits,stateAt (longUnary m).fits,long,long,full,full,
      show (program m).size=m+2 by rfl,Nat.add_mod_right])
  intro t l
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
  have e := c k (Nat.zero_le _)
  rwa [←run_add,←run_add,←Nat.add_assoc] at e

theorem shortRun (g : Loaded x u (program m) [true]) (t : Nat) :
    listen (run x) t ↔ ∃k,t=u+period*k+24616 ∧ m+1≤k := by
  rw [g.report (shortUnary m).fits]
  apply exists_congr
  intro k
  rw [dies m k]

theorem copyStep (h : k%(m+2)<m) :
    state (feed (program m)) 0 (Twig.input [true,true]) (k+1)=pair true true := by
  rw [stateAt (longUnary m).fits,Ivy.Fifo.tick,copy h,rule,if_pos h]
  rfl

theorem missed (g : Loaded x u (program m) [true,true]) (h : k%(m+2)<m) :
    let a := run x u
    let z := run (write a k false) 11
    fresh a k=true ∧ waiting a k=true ∧
    Ready z (feed (program m)) (k+1) (Twig.input [true]) ∧
    ∀t,listen (run z) t ↔ ∃j,t=period*j+24616 ∧ m-k%(m+2)≤j := by
  have q := g.1.write k false
  rw [copyStep h,pair.left,Nat.zero_add] at q
  have e : fresh (run x u) k=true := by
    rw [fresh,(g.1.received k).2,copyStep h,pair.right];rfl
  have a : waiting (run x u) k=true := by
    rw [waiting,(g.1.stored k).2,stateAt (longUnary m).fits,copy h];rfl
  refine ⟨e,a,q,fun t => ?_⟩
  rw [q.report]
  apply exists_congr
  intro j
  apply and_congr_right
  intro _
  have w := Ivy.Fifo.rest.state (guarded m) (w:=[true]) rfl (by decide) (k+1) j
  have v := future h j
  rw [Ivy.Fifo.revised,copy h] at v
  change Ivy.Fifo.rest (program m) (k+1) [true] j=_ at v
  rw [v,Ivy.Fifo.Reserve.single] at w
  change state (feed (program m)) (k+1) (Twig.input [true]) j=0 ↔ _
  rw [w]
  split
  · exact iff_of_false (by decide) (by omega)
  exact iff_of_true rfl (by omega)

theorem experiment (n m : Nat) :
    ∃e : Encoding,
    (∀j,e.row [false] j≠e.row [true] j ↔ j=16876+sender n+11) ∧
    Loaded (e.row [true]) (setup n) (program m) [true,true] ∧
    Loaded (e.row [false]) (setup n) (program m) [true] ∧
    Ivy.Cyclic (run (e.row [true])) (setup n) (period*(m+2)) ∧
    (∀t,¬listen (run (e.row [true])) t) ∧
    (∀t,listen (run (e.row [false])) t ↔ ∃k,t=setup n+period*k+24616 ∧ m+1≤k) := by
  obtain ⟨e,h⟩ := periodic n true _ (Ivy.Fifo.cyclic (program m))
  have a : Loaded (e.row [true]) (setup n) (program m) [true,true] := by
    rw [h];exact loaded n true true _
  have b : Loaded (e.row [false]) (setup n) (program m) [true] := by
    rw [h];exact loaded n true false _
  exact ⟨e,fun j => by rw [h,h];exact one n true _ j,a,b,(good a).1,(good a).2,shortRun b⟩

end Reserve
end Rule30.ForwardLoom.Bend.Wheel
