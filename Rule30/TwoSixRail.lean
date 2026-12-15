import Rule30.TwoSixPilotSparse
import Rule30.CompassBellPortRead

/-!
In a right-moving frame, use the first ten cells of the marker
orbit for a 64-tick reference. Below them write a permanent lane.
At most three cells per bit suffice. Doubling columns in the same
prefix will also serve as live arithmetic rays.
-/
namespace Rule30.Two.Six.Rail
open Rotor.Front.Pair.Compass.Bell.Port (Lane)
open Ray.Field (Board Calibrated)
open Transit.Post (marker ray rays)
open Ruler (frame)

def base : Lane := ⟨5,64,marker⟩

def line (w : List Bool) := (base.write w).put true
def radius (n : Nat) := 9+3*n
def install (w : List Bool) : Board := ⟨(line w).x,radius (w.length+1)⟩

theorem ready : base.Ready := by
  refine ⟨?_,by decide,?_⟩
  · intro i l
    exact (Ray.block 64 i l).trans (congrFun (Ruler.origin marker) i)
  intro i l
  change i<5 at l
  simp only [base,marker,decide_eq_false (by omega : ¬i=14)]

theorem head (w : List Bool) (i : Int) (l : 5≤i) : (install w).row i=marker i := by
  have h : (base.write w).a≤5 := (base.write_range w).2
  exact ((base.write w).put_above true i (by omega)).trans (base.write_above w i l)

theorem low (w : List Bool) : 14-↑(install w).width≤(line w).a := by
  have a := (base.write w).put_range true
  have b : 5-3*↑w.length≤(base.write w).a := (base.write_range w).1
  simp only [install,line,radius]
  omega

theorem edge (w : List Bool) : Center.Edge (install w).row (line w).a :=
  ⟨(base.write w).put_bit _,((ready.write w).put true).2.2⟩

theorem calibrated (w : List Bool) : Calibrated (install w) := by
  refine ⟨⟨0,?_⟩,_,low w,edge w⟩
  rw [Ray.bank,Ruler.origin]
  exact head w

private def blank : Period := ⟨[false],by decide⟩

def encoder : Encoding where
  left := blank
  right := blank
  start w := 14-↑(install w).width
  data w := List.ofFn fun j : Fin ((install w).width+1) =>
    (install w).row (14-↑(install w).width+↑j.val)

theorem length (w : List Bool) :
    (encoder.data w).length=10+3*(w.length+1) := by
  simp only [encoder,List.length_ofFn,install,radius];omega

theorem physical (w : List Bool) : encoder.row w=(install w).row := by
  funext i
  have b (n : Nat) : blank.read n=false := by simp [blank,Period.read]
  rw [Encoding.row]
  change (if i<14-↑(install w).width then blank.read _ else
    let j := (i-(14-↑(install w).width)).toNat
    if h : j<(encoder.data w).length then (encoder.data w).get ⟨j,h⟩
    else blank.read _)=_
  split
  · rename_i u
    rw [b,(edge w).2 _ (Int.lt_of_lt_of_le u (low w))]
  rename_i h
  dsimp only
  split
  · simp only [encoder,List.get_eq_getElem,List.getElem_ofFn,
      show 14-↑(install w).width+↑(i-(14-↑(install w).width)).toNat=i by omega]
  rename_i l
  rw [show (encoder.data w).length=(install w).width+1 from List.length_ofFn] at l
  rw [b,(calibrated w).empty _ (by omega)]

def align (x : Row) :=
  Transit.Front.find x 1 ray 0 0 (fun _ => false) 6

theorem small {i : Nat} (l : i<6) : 5≤ray i ∧ ray i<14 := by
  have b := rays.upper i
  rw [Transit.Post.base.1] at b
  by_cases z : i=5
  · rw [z,Ray.positions.2.2];decide
  have g := rays.earlier (show i<5 by omega)
  rw [Ray.positions.2.2] at g
  omega

theorem align_eq {x : Row} {t : Nat} (a : ∀ i≥5, x i=Ray.bank t i) :
    align x=Ray.sync t (fun _ => false) 6 := by
  have g (n : Nat) (l : n≤6) :
      Transit.Front.find x 1 ray 0 0 (fun _ => false) n=Ray.sync t (fun _ => false) n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Transit.Front.find,ih (by omega)]
      simp only [Ray.sync,Transit.Front.find,Transit.Front.sample,Nat.pow_zero,Nat.one_mul,
        Nat.zero_add]
      rw [Ruler.same a _ _ (small l).1,Ray.bank,←Ruler.add]
  exact g 6 (Nat.le_refl _)

theorem aligned {x : Row} {t : Nat} (a : ∀ i≥5, x i=Ray.bank t i) :
    align x<64 ∧ 64∣t+align x := by
  rw [align_eq a]
  obtain ⟨l,h⟩ := Ray.lock t (fun _ => false) 6
  refine ⟨l,Nat.dvd_of_mod_eq_zero ?_⟩
  have u := Ray.Boundary.congruent 6 (t+Ray.sync t (fun _ => false) 6) 0 (by
    intro i b
    rw [h i b,Ray.raw,Ray.bank,Ruler.origin,marker,
      decide_eq_false (by have := (small b).2;omega)])
  exact u

def read (x : Row) (n : Nat) := (base.view (frame x (align x))).read n

theorem read_all (w : List Bool) (t n : Nat) (l : w.length≤n) :
    ∃ tail, read ((install w).after t).row n=w++tail := by
  have a : ∀ i≥5, ((install w).after t).row i=Ray.bank t i := Ruler.same (head w) t
  have d : base.p∣t+align ((install w).after t).row := (aligned a).2
  have e (i : Int) (b : i≥(base.write w).a) : (install w).row i=(base.write w).x i :=
    (base.write w).put_above true i b
  have z := Lane.recovered ready w e d l
  rw [Ruler.add] at z
  exact z

end Rule30.Two.Six.Rail
