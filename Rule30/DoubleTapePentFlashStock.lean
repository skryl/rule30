import Rule30.DoubleTapePentFlashRun

/-!
A five-state station can open directly onto pure stock. Its own
certified intermediate prefixes suffice to hold the border until
the last ten-tick crossing reveals a free right-going lane. There
is no terminal projection or closing command.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Flash
open Ruler Routing.Op Receiver.Wave.Dispatch
set_option Elab.async false

def tail : Row := fun j => stock 0 (j-2)
def End (x : Row) (q : State) := Down x tail ∧ Mode x q

private def epoch (q : State) (i : Nat) := if i=0 then 0 else atLeg q i
private def data (q : State) (i : Nat) := if i=0 then raw q else value q i
private def size (q : State) (i : Nat) := if i=0 then width q else lead q i+2

variable {x : Row} {q : State} {t i : Nat} {j : Int}

private theorem at_epoch (h : Mode x q) (le : i≤q.val) :
    Fits (frame x (epoch q i)) (-2) (size q i) (data q i) := by
  by_cases z : i=0
  · subst i;rw [epoch,if_pos rfl,Ruler.origin];exact h.now
  rw [epoch,size,data,if_neg z,if_neg z,if_neg z]
  exact h.later i (by omega) le

set_option maxHeartbeats 4000000 in
private theorem checked (q : State) (i : Fin 4) (j : Fin 10) :
    let u := epoch q i.val+j.val
    let v := data q i.val
    let n := Quick.clear v (size q i.val) j.val
    let w := evolve v j.val
    i.val<q.val → (i.val=0 → j.val+q.val<10) →
      0<n ∧ w.testBit 0=stock u (-2) ∧
      (stock u (-2)=true ∨ (1<n ∧ w.testBit 1=stock u (-1))) := by
  decide +revert +kernel

theorem border (h : Mode x q) (lt : t<9*q.val) :
    frame x t (-2)=stock t (-2) ∧
    (frame x t (-2) || frame x t (-1))=(stock t (-2) || stock t (-1)) := by
  let i := (t+q.val)/10
  let j := t-epoch q i
  have l : i<q.val := by unfold i;omega
  have e : epoch q i+j=t ∧ j<10 ∧ (i=0 → j+q.val<10) := by
    unfold j epoch atLeg
    split <;> unfold i at * <;> omega
  have a := checked q ⟨i,by omega⟩ ⟨j,e.2.1⟩ l e.2.2
  dsimp only at a
  rw [e.1] at a
  have b := Quick.reveal (at_epoch h (Nat.le_of_lt l)) j
  rw [←Ruler.add,e.1] at b
  have c : frame x t (-2)=stock t (-2) := (b 0 a.1).trans a.2.1
  refine ⟨c,?_⟩
  rcases a.2.2 with r|⟨n,v⟩
  · rw [c,r,Bool.true_or,Bool.true_or]
  have g : frame x t (-1)=stock t (-1) := (b 1 n).trans v
  rw [c,g]

theorem End.west (h : End x q) (le : t≤9*q.val) (hi : j< -2) :
    frame x t j=stock t j := by
  induction t generalizing j with
  | zero =>
    have a := h.1 (j+2) (by omega)
    rwa [Ruler.origin,shift,tail,show j+2+ -2=j by omega,Int.add_sub_cancel] at *
  | succ t ih =>
    have b := border h.2 le
    have low {k : Int} (l : k< -2) := ih (by omega) l
    have more : ∀ k≤(-2:Int),frame x t k=stock t k := by
      intro k l
      by_cases p : k< -2
      · exact low p
      rw [show k= -2 by omega,b.1]
    rw [Ruler.add,stock.next,tick,low hi]
    by_cases a : j= -3
    · subst j
      exact congrArg (fun z => stock t (-3) ^^ z) b.2
    rw [more _ (by omega),more _ (by omega)]

private def snapshot (q : State) (i : Nat) :=
  if i<3 then stock (9*q.val) (-5+i) else (value q q.val).testBit (i-3)

private theorem final (h : Mode x q) :
    Fits (frame x (9*q.val)) (-2) (2*q.val+2) (value q q.val) := by
  by_cases z : q.val=0
  · have ze : q=0 := Fin.ext z
    subst q
    rw [show 9*(0:State).val=0 from rfl,Ruler.origin]
    exact h.now
  have a := h.later q.val (by omega) (Nat.le_refl _)
  rwa [atLeg,lead,show 10*q.val-q.val=9*q.val by omega,
    show 11*q.val-9*q.val=2*q.val by omega] at a

private theorem last (h : End x q) (l : i<2*q.val+5) :
    frame x (9*q.val) (-5+i)=snapshot q i := by
  rw [snapshot]
  split
  · exact h.west (Nat.le_refl _) (by omega)
  rw [show (-5:Int)+↑i= -2+↑(i-3:Nat) by omega,final h.2 _ (by omega)]

theorem End.lane (h : End x q) :
    Lane .right (frame x (9*q.val)) (9*q.val) (-5+2*(q.val:Int)) := by
  refine ⟨?_,Stride.head ?_,?_⟩
  · change (95+(-5+2*(q.val:Int))+11*↑(9*q.val:Nat))%101=90
    omega
  · intro i hi
    change i<5 at hi
    rw [show (-5:Int)+2*q.val+i= -5+↑(2*q.val+i:Nat) by omega,last h (by omega)]
    exact (show ∀ s : State,∀ k : Fin 5,
      snapshot s (2*s.val+k.val)=(17:Nat).testBit k.val by decide +kernel) q ⟨i,hi⟩
  intro k hi
  rw [Bool.false_and,Bool.xor_false]
  by_cases a : k< -5
  · exact h.west (Nat.le_refl _) (by omega)
  let i := (k+5).toNat
  have p : k= -5+↑i := by unfold i;omega
  rw [p,last h (by omega)]
  exact (show ∀ s : State,∀ z : Fin 8,z.val<2*s.val →
    snapshot s z.val=stock (9*s.val) (-5+z.val) by decide +kernel) q ⟨i,by omega⟩ (by dsimp;omega)

theorem End.away (h : End x q) (t : Nat) (j : Int) (hi : j≤ -28) :
    run x t j=stock t (j-t) := by
  by_cases l : t<9*q.val
  · have s := h.west (Nat.le_of_lt l) (show j-t< -2 by omega)
    rwa [frame,Int.sub_add_cancel] at s
  let n := (t-9*q.val)/10+1
  have a := (h.lane.right n).2 (t-9*q.val) (by unfold n;omega) (j-t) (by unfold n;omega)
  rwa [←Ruler.add,Nat.add_sub_of_le (by omega),frame,Int.sub_add_cancel] at a

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Flash
