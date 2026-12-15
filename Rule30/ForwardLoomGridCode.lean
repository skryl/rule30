import Rule30.ForwardLoomGridClock

/-! The same two tails, starting coordinate, and allocated data
width for every input at one length. The two operand fields are
read independently. -/
namespace Rule30.ForwardLoom.Grid
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Fast (precision)
open Rotor.Front.Pair.Compass.Pulse (Word)
open Spark.Source (program)

def extent (n : Nat) : Nat → Nat
  | 0 => (mount n 0).width (Glass.right program)
  | i+1 => max (extent n i) ((mount n (i+1)).width (Glass.right program))

def install (w : Word) :=
  let n := readSize w.length
  let i := operand n w
  let j := operand2 n i w
  board n i j w

def code : Encoding where
  left := Rounds.left
  right := Watched.code.right
  start _ := site 0
  data w :=
    let n := readSize w.length
    List.ofFn fun i : Fin (extent n n) => install w (site 0+↑i.val)

variable (n : Nat) {i j k : Nat}

theorem wide (h : i≤k) : (mount n i).width (Glass.right program)≤extent n k := by
  induction k with
  | zero => rw [show i=0 by omega,extent];exact Nat.le_refl _
  | succ k ih =>
    rw [extent]
    rcases Nat.lt_or_eq_of_le h with l|rfl
    · exact Nat.le_trans (ih (by omega)) (Nat.le_max_left ..)
    exact Nat.le_max_right ..

theorem reading (h : i≤n) (l : j≤n) : install (input n i j)=board n i j (input n i j) := by
  rw [install,lengthIn n h l,recover,parsed n h,parsed2 n h l]

theorem installed (h : i≤n) (l : j≤n) :
    code.row (input n i j)=board n i j (input n i j) := by
  funext a
  rw [Encoding.row]
  dsimp only [code]
  rw [lengthIn n h l,recover,reading n h l]
  split
  · rename_i d
    rw [(opened n i j (input n i j)).armed.1 _ d]
    simp only [Rounds.left,Period.read,List.get_eq_getElem,List.getElem_ofFn,List.length_ofFn]
    exact Rotor.Front.Pair.Compass.Queue.Flare.same (by omega)
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    rw [show site 0+↑(a-site 0).toNat=a by omega]
  rename_i d
  rw [List.length_ofFn] at d
  have g := wide n h
  rw [board,(mount n i).blank _ (Glass.right program) (roomFor n) _ (by omega)]
  simp [Watched.code,Period.read]

theorem encoded (h : i≤n) (l : j≤n) : code.row (input n i j)=(clock n i j).x :=
  installed n h l

theorem opening (h : i≤n) (l : j≤n) : Spark.Gate (code.row (input n i j)) (ticks n i) := by
  rw [installed n h l];exact opened ..

theorem original (h : i≤n) (l : j≤n) (w : Word) (b : w.length≤size n) :
    let q := mount n i
    (q.ref0 (dial n j)).parse (q.view (code.row (input n i j))) 0 w=true ↔ input n i j=w := by
  rw [encoded n h l]
  apply (mount n i).original (dial n j) (input n i j) w
  change precision 0 w≤Spark.rank (index n i)
  have := margin n i;unfold precision Spark.rank;omega

end Rule30.ForwardLoom.Grid
