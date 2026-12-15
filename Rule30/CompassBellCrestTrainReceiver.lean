import Rule30.CompassBellCrestTrainHead

namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split.Grid.Borrow.Train
open HiddenTile
open Register (detector)
open Buffer (zeros)
open Swap (lift)

theorem arrivedFinal (a : Input) :
    (∀ i : Int, i< -1 → scene a (checkAt a.h) i=zeros i) ∧
    scene a (checkAt a.h) (-1)=decide a.hit := by
  have z : Turn.State (board a) (space a.h) false (lift (plan a)++[]) := by
    rw [List.append_nil];exact installed a
  have f := Turn.across _ z
  rw [Turn.State,gates,decision,List.length_nil,Turn.chain,
    show Turn.origin (space a.h) 0=Turn.port (space a.h) by simp [Turn.origin]] at f
  have g := (Turn.docked f.2).received (by unfold space;omega)
  rw [f.1,←run_add,←run_add,←Nat.add_assoc] at g
  have q := terminal a.h
  unfold time Turn.report at q
  simp only [scene,Nat.add_right_cancel q];exact g

theorem candidate (a : Input) :
    (atStep a (checkAt a.h)).phase=target.mark ∧
      (atStep a (checkAt a.h)).tape.head?=some (decide a.hit) := by
  have p : Ready a (checkAt a.h) := live a
  have q : (atStep a (checkAt a.h)).phase=target.mark := by
    apply Fin.ext
    rw [phaseAt p]
    change checkAt a.h%36=15
    have even (i : Nat) : total a.h i%2=0 := by
      induction i with
      | zero => rfl
      | succ i ih => rw [total,span,Borrow.span];omega
    have := even a.h
    unfold checkAt begin;omega
  refine ⟨q,?_⟩
  by_cases h : a.hit
  · rw [decide_eq_true h];exact (first h).2.2
  have g := active p
  have z : (atStep a (checkAt a.h)).tape.head?≠some true := fun f => quiet h _ ⟨q,f⟩
  rw [decide_eq_false h]
  generalize (atStep a (checkAt a.h)).tape=u at *
  rcases u with _|⟨(_|_),_⟩ <;> simp_all

theorem literal (a : Input) :
    (atStep a (checkAt a.h)).tape.head?=some (scene a (checkAt a.h) (-1)) := by
  rw [(candidate a).2,(arrivedFinal a).2]

theorem controls (a : Input) (b : Bool) :
    detector.fires (step (Input.force (scene a (checkAt a.h)) b)) ↔ b=true := by
  have g : ∀ i : Int, i< -1 → Input.force (scene a (checkAt a.h)) b i=zeros i := by
    intro i hi
    rw [Input.force,if_neg (by omega)]
    exact (arrivedFinal a).1 i hi
  have q := Register.verdict (b:=false) (c:=false) (d:=false) b g (by rw [Input.force,if_pos rfl])
  simpa using q

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split.Grid.Borrow.Train
