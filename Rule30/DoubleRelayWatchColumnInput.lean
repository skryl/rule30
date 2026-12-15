import Rule30.DoubleRelayWatchColumnRead

/-!
One finite-patch encoder uses the same outward periods on every pair.
The patch starts at site nine and ends exactly at the rightmost one.
-/
namespace Rule30.Two.Feedback.Five.Watch.Window
open Rule30.Rotor.Front.Pair.Compass.Queue.Flare

def quick (a y : Nat) : Rig := ⟨a.log2+1,y+1⟩
def shape (w : List Bool) := quick (parse w).1 (parse w).2
def begin (w : List Bool) := (shape w).input (parse w).1 (parse w).2 false
def size (w : List Bool) := ((shape w).site-(parse w).2-8).toNat

theorem length (w : List Bool) :
    ↑(size w)=(shape w).site-(parse w).2-8 ∧
    3*size w≤23*(parse w).2+365*(shape w).w+479 := by
  have p := bounds (shape w).age
  have v : (shape w).age=(parse w).2+1+13*(shape w).w := rfl
  unfold size Rig.site center
  have u : 3*pin (shape w).age=3*Key.address (index (shape w).age)+51 := by
    unfold pin Key.tap;omega
  omega

theorem equipped (w : List Bool) : Armed (begin w) (site 0) :=
  (shape w).prepared _ _ false Nat.lt_log2_self rfl

theorem last (w : List Bool) :
    begin w (8+↑(size w))=true ∧ ∀ j : Int, 8+↑(size w)<j → begin w j=false := by
  have r := (shape w).fields (parse w).1 false (parse w).2
  rw [show 8+↑(size w)=(shape w).site-(parse w).2 by have := (length w).1;omega]
  exact ⟨r.2.1,r.2.2.1⟩

def encoder : Encoding where
  left := Rounds.left
  right := ⟨[false],by decide⟩
  start _ := site 0
  data w := List.ofFn fun i : Fin (size w) => begin w (site 0+↑i.val)

theorem row (w : List Bool) : encoder.row w=begin w := by
  funext i
  rw [Encoding.row]
  dsimp only [encoder]
  split
  · rename_i h
    rw [(equipped w).1 i h]
    simp only [Rounds.left,Period.read,List.get_eq_getElem,List.getElem_ofFn,List.length_ofFn]
    exact same (by omega)
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    rw [show site 0+↑(i-site 0).toNat=i by omega]
  rename_i h
  rw [List.length_ofFn] at h
  rw [(last w).2 _ (by unfold site at *;omega)]
  simp [Period.read]

theorem install (w : List Bool) : sim.Rel (initial w) (encoder.row w) := by
  rw [row]
  exact init _ _ (c:=shape w) Nat.lt_log2_self (Nat.le_refl _)

theorem pair (a y : Nat) :
    let c := quick a y
    let x := encoder.row (word a y)
    x=c.input a y false ∧
    (Halts (step code) (stopped code) (Watch.first a y) ↔ alarm.eventually x) ∧
    (alarm.eventually x ↔ Column.detects x) ∧
    (Column.detects x ↔ y%2=0 ∧ a=0) ∧
    (y%2=0 → a=0 →
      Column.initialPair x (date c.age) ∧
      alarm.fires (run x (date c.age)) ∧ ∀ i<date c.age, ¬alarm.fires (run x i)) ∧
    (x 2=false ∧ run x 1 2=true) := by
  let c := quick a y
  have b : encoder.row (word a y)=c.input a y false := by rw [row,begin,shape,parsed]
  have fit : a<2^c.w := Nat.lt_log2_self
  have ok : y+1≤c.capacity := Nat.le_refl _
  have z := coupled a y fit ok
  have g := c.clock a y fit ok
  have e : c.date (y+1)=date c.age := rfl
  rw [e] at g
  have m := Column.minimal (equipped (word a y))
  rw [←row] at m
  refine ⟨b,?_,?_,?_,?_,m⟩
  · rw [b];exact z.1
  · rw [b];exact z.2.1
  · rw [b];exact z.2.2
  intro h k
  rw [b]
  have p := g.sound (by simp [h,k])
  exact ⟨p.1,p.2,g.quiet⟩

end Rule30.Two.Feedback.Five.Watch.Window
