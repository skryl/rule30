import Rule30.CompassBellCrestSwapTail

/-!
A modified head can replace a full earlier history. The two reached
rows then agree through the contact cell. Western equality continues
at every later Turn boundary, including all later sampled heads.
Both runs agree about the detector on every future ordinary tick.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split.Grid.Borrow.Swap
open HiddenTile
open Register (detector)

def transplanted (a b : Input) (i : Nat) := replace a i (tap b i)
def Contact (x y : Row) (j : Int) := ∀z≤j,x z=y z

variable {a b : Input} {i j : Nat} {x y : Row} {n : Nat}
  {v : Bool} {ops : List Turn.Command}

theorem through (p : Turn.State x n v ops) (q : Turn.State y n v ops) :
    Contact x y (Turn.origin n ops.length) := by
  intro z h
  rcases show z<Turn.origin n ops.length ∨ z=Turn.origin n ops.length by omega with g|g
  · exact (p.2 z g).trans (q.2 z g).symm
  rw [g,p.1,q.1]

theorem march (p : Turn.State x n v ops) (q : Turn.State y n v ops)
    (k : Nat) (l : k≤ops.length) :
    Contact (run x (Turn.duration k)) (run y (Turn.duration k))
      (Turn.origin n (ops.length-k)) := by
  have g : ops=(ops.take k)++ops.drop k := (List.take_append_drop _ _).symm
  rw [g] at p q
  have a := through (Turn.across _ p) (Turn.across _ q)
  rw [List.length_take,Nat.min_eq_left l,List.length_drop] at a
  exact a

theorem shared (e : Same a b i) (l : i<a.h) :
    Turn.State (transplanted a b i) (space b.h) (carry b i) (lift (rest b i)) := by
  rw [transplanted,value (a:=b) (show i<b.h by rw [←e.height];exact l),
    ←e.rest l,←e.height]
  exact changed l _

theorem continuous (e : Same a b i) (l : i<a.h)
    (t : Nat) (u : t/78≤(lift (rest b i)).length) :
    Contact (run (transplanted a b i) t) (run (atHead b i) t)
      (spot b i-59*↑(t/78)-↑(t%78)) := by
  have g : i<b.h := by rw [←e.height];exact l
  have q := march (shared e l) (reached g) (t/78) u
  rw [location g]
  intro z h
  have p : t=Turn.duration (t/78)+t%78 := by unfold Turn.duration;omega
  conv => lhs;rw [p,run_add]
  conv => rhs;rw [p,run_add]
  exact light_cone (fun w _ h' => q w (by unfold Turn.origin at *;omega))

theorem laterHead (e : Same a b i) (l : i≤j) (u : j<a.h) :
    let d := tick a (visit a j)-tick a (visit a i)
    let z := run (transplanted a b i) d
    Contact z (atHead b j) (spot b j) ∧
    (b.atStep (visit b j)).tape.head?=some (z (spot a j)) := by
  have l' : i<a.h := by omega
  have g : i<b.h := by rw [←e.height];exact l'
  have h : j<b.h := by rw [←e.height];exact u
  have p := e.later l
  let d := tick a (visit a j)-tick a (visit a i)
  have w : slots b i≤slots b j := by
    rcases Nat.lt_or_eq_of_le l with s|s
    · have v := Borrow.order b s h
      rw [aligns g,aligns h] at v;omega
    rw [s];omega
  have m := room g
  have r := room h
  have v : d=78*(slots b j-slots b i) := by
    unfold d
    rw [e.date l',p.date u,arrived g,arrived h,Turn.duration,Turn.duration];omega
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
  rw [p.address u,sampled h,tap]
  exact congrArg some (q _ (Int.le_refl _)).symm

theorem sameReport (e : Same a b i) (l : i<a.h) (t : Nat) :
    detector.fires (run (transplanted a b i) t) ↔
    detector.fires (run (atHead b i) t) := by
  have g : i<b.h := by rw [←e.height];exact l
  rw [verdict g (shared e l),verdict g (reached g)]

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split.Grid.Borrow.Swap
