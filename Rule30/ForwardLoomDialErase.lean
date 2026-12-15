import Rule30.ForwardLoomDialFront

/-! The lag diagnostics always use the unmodified launch
calendar for comparison. They are other initial rows. The
change in cells can extend arbitrarily far below the selected
ray and is not claimed to be a single-site intervention. -/
namespace Rule30.SparseTag.Ratio.Dial
open ForwardLoom
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue (launch)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open Focus.Path (state elapsed)
open Scale (detector)

variable (n : Nat) {i j : Nat}

def entry := launch 0 (raw n true)
def variant (i : Nat) := start n (entry n+lag n (defects i))
def head (i : Nat) := Glass.slot (clock n (entry n)) i
def ageAt (i : Nat) := elapsed program (raw n true) i
def atTime (i : Nat) := (clock n (entry n)).P*ageAt n i
def observed (x : Row) (i : Nat) := Ruler.frame x (atTime n i)
def atStep (i : Nat) := state program (raw n true) i

theorem date (l : i≤index n) :
    (clock n (entry n)).E+ageAt n i=launch (3*i) (atStep n i).tape :=
  (Focus.Path.reaches (Lens.existsAt n true l).1).2

theorem changed (l : i≤index n) (j : Nat) :
    Rightmost (observed n (variant n i) j)
      ((clock n (entry n)).row (ageAt n j)) (head n i) := by
  rw [Clock.row,(actual n (entry n)).1]
  exact allTimes n (entry n) (h:=defects i) (by unfold defects address;omega) _

theorem before (l : i≤index n) (g : j<i) (t : Nat) :
    Glass.read (Ruler.frame (variant n i) t) (head n j)=
      Glass.read (Ruler.frame (start n (entry n)) t) (head n j) :=
  safe n (entry n) l g t

theorem high (l : i<index n) {b : Bool} {v : Bits} (g : (atStep n i).tape=b::v) :
    let c := clock n (entry n)
    let t := atTime n i
    let r := head n i+↑t
    run c.x t r=b ∧ run (variant n i) t r=(!b) := by
  have h := date n (Nat.le_of_lt l)
  rw [g] at h
  have p := (programmed n (entry n) l).fired h
  rw [Glass.read] at p
  have u : (clock n (entry n)).row (ageAt n i) (head n i)=b :=
    (Prod.mk.inj p).1
  have z := Bool.eq_not_of_ne (changed n (Nat.le_of_lt l) i).1
  rw [u] at z
  exact ⟨u,z⟩

theorem erased (l : i≤index n) {v : Bits} (g : (atStep n i).tape=true::v)
    (k : Nat) (w : Bits) :
    (clock n (entry n)).parse (observed n (variant n i) i) k (true::w)=false := by
  have e := date n l
  rw [g] at e
  exact Clock.erased e (changed n l i) k w

theorem later (a : i<j) (l : j≤index n) (k : Nat) (w : Bits) :
    (clock n (entry n)).parse (observed n (variant n i) j) (3*k) w=false :=
  Glass.disrupt (date n l) a (by omega) (Int.le_refl _)
    (changed n (by omega : i≤index n) j) k w

theorem alarm (u : size n<i) (v : i+1<index n) :
    detector.eventually (start n (entry n)) ∧ ¬detector.eventually (variant n i) := by
  refine ⟨(result n _).mpr (on n),?_⟩
  rw [variant,result,entry,lost n u v]
  decide

end Rule30.SparseTag.Ratio.Dial
