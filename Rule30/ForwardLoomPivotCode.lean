import Rule30.ForwardLoomPivotClock

/-! One data interval per total length. The number of leading
four-cell blocks determines the first phase and the waiting time.
The rest of the raw tape contributes only its ordinary rank. -/
namespace Rule30.ForwardLoom.Pivot
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Pulse (Word)

def field (w : Word) :=
  let n := readSize w.length
  let i := operand n w
  board n i (w.take (span n i)) (w.drop (span n i))

def code : Encoding where
  left := Rounds.left
  right := Watched.code.right
  start _ := site 0
  data w :=
    List.ofFn fun i : Fin (extent (readSize w.length)) => field w (site 0+↑i.val)

variable (n : Nat) {i j : Nat} {s : Bits}

theorem reading (h : valid n i s) (l : i≤n) (b : j≤n) :
    field (input n i j s)=board n i (pre s) (tail n i j) := by
  rw [field,lengthIn n h l b,recover,parsed n h l,input,←width n h,List.take_left,List.drop_left]

theorem installed (h : valid n i s) (l : i≤n) (b : j≤n) :
    code.row (input n i j s)=board n i (pre s) (tail n i j) := by
  funext a
  rw [Encoding.row]
  dsimp only [code]
  rw [lengthIn n h l b,recover,reading n h l b]
  split
  · rename_i d
    rw [(opening n i (pre s) (tail n i j) (width n h) l).armed.1 _ d]
    simp only [Rounds.left,Period.read,List.get_eq_getElem,List.getElem_ofFn,List.length_ofFn]
    exact Rotor.Front.Pair.Compass.Queue.Flare.same (by omega)
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    rw [show site 0+↑(a-site 0).toNat=a by omega]
  rename_i d
  rw [List.length_ofFn] at d
  rw [blank _ _ _ _ _ (by omega)]
  simp [Watched.code,Period.read]

theorem reverse (h : valid n i s) (l : i≤n) (b : j≤n)
    (w : Word) (k : w.length≤size n) :
    let q := mount n
    (q.ref0 (selected n)).parse (q.view (code.row (input n i j s))) 0 w=true ↔ input n i j s=w := by
  rw [installed n h l b]
  exact original n i _ _ (width n h) l w k

theorem faithful {a b : Nat} {r : Bits} (h : valid n i s) (l : i≤n) (d : j≤n)
    (e : valid n a r) (p : a≤n) (q : b≤n)
    (g : code.row (input n i j s)=code.row (input n a b r)) : input n i j s=input n a b r := by
  have u := Nat.le_of_eq (lengthIn n e p q)
  have z := (reverse n h l d _ u).mp
  rw [g] at z
  exact z ((reverse n e p q _ u).mpr rfl)

theorem linked (h : valid n i s) (l : i≤n) :
    code.row (full n i s)=Ruler.frame (commonRow n) (elapsed n i (pre s)) :=
  (installed n h l l).trans (sameBoard n i _ l)

end Rule30.ForwardLoom.Pivot
