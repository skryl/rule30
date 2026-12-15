import Rule30.ForwardLoomCadenceClock

/-! A fixed data interval at each length. The two raw input
arguments affect a board through separate launch ranks. -/
namespace Rule30.ForwardLoom.Cadence
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Pulse (Word)

def field (w : Word) :=
  let n := scale w.length
  board n (w.take (span n)) (w.drop (span n))

def code : Encoding where
  left := Rounds.left
  right := Watched.code.right
  start _ := site 0
  data w :=
    List.ofFn fun i : Fin (extent (scale w.length)) => field w (site 0+↑i.val)

variable (n : Nat) {u v : Word}

theorem reading (h : u.length=span n) (l : (u++v).length=size n) :
    field (u++v)=board n u v := by
  rw [field,l,recover,←h,List.take_left,List.drop_left]

theorem installed (h : u.length=span n) (l : (u++v).length=size n) :
    code.row (u++v)=board n u v := by
  funext i
  rw [Encoding.row]
  dsimp only [code]
  rw [l,recover,reading n h l]
  split
  · rename_i a
    rw [(opening n u v h).armed.1 _ a]
    simp only [Rounds.left,Period.read,List.get_eq_getElem,List.getElem_ofFn,List.length_ofFn]
    exact Rotor.Front.Pair.Compass.Queue.Flare.same (by omega)
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    rw [show site 0+↑(i-site 0).toNat=i by omega]
  rename_i a
  rw [List.length_ofFn] at a
  rw [blank _ _ _ _ (by omega)]
  simp [Watched.code,Period.read]

theorem reverse (h : u.length=span n) (l : (u++v).length=size n)
    (w : Word) (k : w.length≤size n) :
    let q := mount n
    (q.ref0 (selected n)).parse (q.view (code.row (u++v))) 0 w=true ↔ u++v=w := by
  rw [installed n h l]
  exact original n u v h w k

theorem faithful {r z : Word} (h : u.length=span n) (l : (u++v).length=size n)
    (g : r.length=span n) (b : (r++z).length=size n)
    (e : code.row (u++v)=code.row (r++z)) : u++v=r++z := by
  have p := (reverse n h l (r++z) (Nat.le_of_eq b)).mp
  rw [e] at p
  exact p ((reverse n g b _ (Nat.le_of_eq b)).mpr rfl)

end Rule30.ForwardLoom.Cadence
