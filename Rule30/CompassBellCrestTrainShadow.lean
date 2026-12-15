import Rule30.CompassBellCrestTrainTail

/-!
A modified head can replace a full earlier history. The two contact
rows then agree through the contact cell. Western equality continues
at every later Turn boundary, including all later sampled heads.
Both runs agree about the detector on every future ordinary tick.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split.Grid.Borrow.Train
open HiddenTile
open Register (detector)

def transplanted (a b : Input) (i : Nat) := replace a i (tap b i)
open Swap (Same lift Contact march)
variable {a b : Input} {i j : Nat}

theorem shared (e : Same a b i) (l : i<a.h) :
    Turn.State (transplanted a b i) (space b.h) (carry b i) (lift (rest b i)) := by
  rw [transplanted,value (a:=b) (show i<b.h by rw [←e.height];exact l),
    ←sameRest e l,←e.height]
  exact changed l _

theorem continuous (e : Same a b i) (l : i<a.h)
    (t : Nat) (u : t/78≤(lift (rest b i)).length) :
    Contact (run (transplanted a b i) t) (run (atHead b i) t)
      (spot b i-59*↑(t/78)-↑(t%78)) := by
  have g : i<b.h := by rw [←e.height];exact l
  have q := march (shared e l) (contact g) (t/78) u
  rw [location g]
  intro z h
  have p : t=Turn.duration (t/78)+t%78 := by unfold Turn.duration;omega
  conv => lhs;rw [p,run_add]
  conv => rhs;rw [p,run_add]
  exact light_cone (fun w _ h' => q w (by unfold Turn.origin at *;omega))

theorem laterHead (e : Same a b i) (l : i≤j) (u : j<a.h) :
    let d := tick a.h (visit a j)-tick a.h (visit a i)
    let z := run (transplanted a b i) d
    Contact z (atHead b j) (spot b j) ∧
    (atStep b (visit b j)).tape.head?=some (z (spot a j)) := by
  have l' : i<a.h := by omega
  have g : i<b.h := by rw [←e.height];exact l'
  have h : j<b.h := by rw [←e.height];exact u
  have p := e.later l
  let d := tick a.h (visit a j)-tick a.h (visit a i)
  have w : slots b i≤slots b j := by
    rcases Nat.lt_or_eq_of_le l with s|s
    · have v := order b s h
      rw [aligns g,aligns h] at v;omega
    rw [s];omega
  have m := room g
  have r := room h
  have v : d=78*(slots b j-slots b i) := by
    unfold d
    rw [sameDate e l',sameDate p u,arrived g,arrived h,Turn.duration,Turn.duration];omega
  have q := continuous e l' d (by omega)
  have bq : spot b i-59*↑(d/78)-↑(d%78)=spot b j := by
    rw [location g,location h]
    unfold Turn.origin;omega
  have t : run (atHead b i) d=atHead b j := by
    rw [atHead,atHead,scene,scene,←run_add,arrived g,arrived h,Turn.duration,Turn.duration]
    exact congrArg (run (board b)) (by omega)
  rw [bq,t] at q
  refine ⟨q,?_⟩
  dsimp only
  rw [sameAddress p u,sampled h,tap]
  exact congrArg some (q _ (Int.le_refl _)).symm

theorem sameReport (e : Same a b i) (l : i<a.h) (t : Nat) :
    detector.fires (run (transplanted a b i) t) ↔
    detector.fires (run (atHead b i) t) := by
  have g : i<b.h := by rw [←e.height];exact l
  rw [verdict g (shared e l),verdict g (contact g)]

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split.Grid.Borrow.Train
