import Rule30.CompassBellCrestSwapShadow

namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split.Grid.Borrow.Swap
open HiddenTile
open Register (detector)
open Buffer (zeros)

theorem arrivedFinal (a : Input) :
    (∀ i : Int, i< -1 → scene a a.checkAt i=zeros i) ∧
    scene a a.checkAt (-1)=decide a.hit := by
  have p := installed a
  have z : Turn.State (board a) (space a.h) false (lift (plan a)++[]) := by
    rw [List.append_nil];exact p
  have f := Turn.across _ z
  rw [Turn.State,extent,spanAll,act,decision,List.length_nil,Turn.chain,
    show Turn.origin (space a.h) 0=Turn.port (space a.h) by simp [Turn.origin]] at f
  have g := (Turn.docked f.2).received (by unfold space Turn.margin;omega)
  rw [f.1,←run_add,←run_add] at g
  simp only [scene,tickAt,time,Turn.read,Turn.report,Nat.add_sub_cancel,length,space]
  simp only [space,length] at g
  rw [Nat.add_assoc]
  exact g

theorem literal (a : Input) :
    (a.atStep a.checkAt).tape.head?=some (scene a a.checkAt (-1)) := by
  rw [a.candidate.2,(arrivedFinal a).2]

theorem terminal (a : Input) (b : Bool) :
    detector.fires (step (Input.force (scene a a.checkAt) b)) ↔ b=true := by
  have g : ∀ i : Int, i< -1 → Input.force (scene a a.checkAt) b i=zeros i := by
    intro i hi
    rw [Input.force,if_neg (by omega)]
    exact (arrivedFinal a).1 i hi
  have q := Register.verdict (b:=false) (c:=false) (d:=false) b g (by rw [Input.force,if_pos rfl])
  simpa using q

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split.Grid.Borrow.Swap
