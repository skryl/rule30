import Rule30.CompassGrowthChoiceRead

/-!
The observer tracks a level, direction and age. It schedules the next
sample from literal sites on the current orbit, without a pass number,
a history of tests or the absolute time. It never edits the tape.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Choice
open Ruler (frame add)

variable (d : Deck)

def advance (z : Row) (p : Point) : Point :=
  let k := address d p.j p.out z
  let r := d.tap k
  let b := z (r+2)
  ⟨if b then k else p.j, frame z 1 r, if b then d.start else p.age+1⟩

def follow (m : Row × Point) : Row × Point :=
  let z := m.1
  let p := m.2
  (frame z (delay d p.j p.out p.age z), advance d z p)

theorem observed {v : Visit} (h : Valid d v) :
    advance d (row d v) v.point=(next d v).point := by
  have a := control d h
  have b := (selected d h).2.flag
  dsimp only [advance,Visit.point] at *
  rw [a.2.1,←a.2.2.1,(selected d h).1,b]
  congr 1
  simp only [next,decide_eq_true_iff]
  split
  · rw [turn]
    split
    · rfl
    split <;> rfl
  rfl

theorem follow_step {v : Visit} (h : Valid d v) :
    follow d (row d v,v.point)=(row d (next d v),(next d v).point) := by
  have e := (control d h).2.2.2
  change (frame (row d v) (delay d v.j v.out v.age (row d v)),advance d (row d v) v.point)=_
  rw [←e,(step d v).2,observed d h]

theorem follow_all {v : Visit} (h : Valid d v) (k : Nat) :
    let w := iterateSource (next d) v k
    iterateSource (follow d) (row d v,v.point) k=(row d w,w.point) := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih =>
    simp only [iterateSource,follow_step d h]
    exact ih (fresh d h)

theorem loop (x y k : Nat) :
    let q := layout x y
    let b := initial x y
    let t := elapsed q b k
    let v := iterateSource (next q) b k
    let z := code.row (input x y)
    k≤t ∧ Valid q v ∧ frame z t=row q v ∧
      iterateSource (follow q) (z,b.point) k=(frame z t,v.point) ∧
      report q (next q v)=action q v.j v.out (q.x v.point) (q.y v.point) (frame z t) ∧
      ∀ r, radius x y v≤r → read (frame z t) r=(x,y,v) := by
  let q := layout x y
  let b := initial x y
  let v := iterateSource (next q) b k
  have i : Valid q b := (installed x y).1
  obtain ⟨a,h,_,u⟩ := trajectory q i k
  refine ⟨a,h,?_,?_,?_,?_⟩
  · rw [prepare];exact u
  · rw [prepare,seed,u];exact follow_all q i k
  · rw [prepare,seed,u];exact update q h
  intro r hr
  rw [prepare,seed,u];exact decoded x y h hr

theorem signal (x y k : Nat) :
    let q := layout x y
    let b := initial x y
    let t := elapsed q b k
    let v := iterateSource (next q) b k
    let z := code.row (input x y)
    let r := q.tap (address q v.j v.out (frame z t))
    run z t (r+↑t)=v.out ∧
      run z (t+1) (r+↑(t+1:Nat))=(run z t (r+↑t) ^^ run z t (r+2+↑t)) ∧
      run z (t+1) (r+↑(t+1:Nat))=(next q v).out ∧
      run z (t+cost q v) (r+↑(t+cost q v))=(next q v).out := by
  let q := layout x y
  let b := initial x y
  let t := elapsed q b k
  let v := iterateSource (next q) b k
  let z := code.row (input x y)
  let r := q.tap (address q v.j v.out (frame z t))
  obtain ⟨_,h,u,_⟩ := loop x y k
  change frame z t r=v.out ∧ frame z (t+1) r=(frame z t r ^^ frame z t (r+2)) ∧
    frame z (t+1) r=(next q v).out ∧ frame z (t+cost q v) r=(next q v).out
  change frame z t=row q v at u
  unfold r
  rw [add _ t 1,add _ t (cost q v),u,(selected q h).1,(step q v).2]
  have a := (selected q h).2
  have b := reuse q h
  exact ⟨a.bit,a.write,b.1,b.2.1.trans b.1⟩

/-- Arbitrarily late large decisions at equal register values and
the same projected state. Only the lower choice makes them differ. -/
theorem unbounded (x y bound : Nat) :
    let q := layout x y
    let z := code.row (input x y)
    ∃ j t, bound<q.total j ∧ 0<q.gain j ∧
      frame z t=examine q j false ∧ frame z (t+q.period (j+1))=examine q j true ∧
      report q (check q j false)=report q (check q j true) ∧
      report q (next q (check q j false))=(j,true,q.total j,0) ∧
      report q (next q (check q j true))=(j,false,q.total j+1,0) := by
  let q := layout x y
  let b := initial x y
  obtain ⟨j,u,g⟩ := more q (2*bound+2*q.pad+4)
  have h : Valid q b := (installed x y).1
  obtain ⟨a,_,_,_,t,l,r⟩ := paired q h j
  have s := q.reach j
  have c := branch q j
  rw [if_pos g] at c
  refine ⟨j,elapsed q b a,by change bound<q.total j;omega,g,?_,?_,?_,c⟩
  · rw [prepare];exact l
  · rw [prepare]
    change frame (row q b) (elapsed q b a+q.period (j+1))=_
    rw [←t] at r;exact r
  exact ((aligned q j false).2).trans (aligned q j true).2.symm

end Rule30.Rotor.Front.Pair.Compass.Growth.Choice
