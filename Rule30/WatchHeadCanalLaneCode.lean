import Rule30.WatchHeadCanalLaneLate

/-! A literal finite patch between periods 533 and 36. For fixed
period and relay length, only its final cell carries the input. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Lane
open Compass.Pulse (Word)
open Ruler (frame)

def east : Period := ⟨List.ofFn fun i : Fin 36 => rail 0 (i.val+1),by simp⟩
def width (m : Nat) := 42*T m+546
def pick (w : Word) := w.head?.getD false
def code (m n : Nat) : Encoding where
  left := wall
  right := east
  start _ := site n+1
  data w := List.ofFn fun i : Fin (width m) => board m n (pick w) (site n+1+↑i.val)

theorem readEast (i : Nat) : east.read i=rail 0 (i+1) := by
  simp only [east,Period.read,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
  exact railEq rfl (by omega)

variable (m n : Nat)

theorem length : bit m n=site n+↑(width m) := by
  unfold bit input root station site distance width
  omega

theorem installed (w : Word) : (code m n).row w=board m n (pick w) := by
  funext i
  rw [Encoding.row]
  dsimp only [code]
  by_cases h : i≤site n
  · rw [if_pos (by omega),wall_read]
    have p := bottom m n (pick w) (site n+1-i-1).toNat
    rw [show site n-↑(site n+1-i-1).toNat=i by omega] at p
    exact p.symm
  rw [if_neg (by omega)]
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn,show site n+1+↑(i-(site n+1)).toNat=i by omega]
  rename_i l
  simp only [List.length_ofFn] at l ⊢
  have q := skyAt m n (pick w) 0 ((i-(site n+1)).toNat-width m)
  rw [Ruler.origin,head,length,
    show site n+↑(width m)+1+↑((i-(site n+1)).toNat-width m:Nat)=i by omega] at q
  rw [readEast,q]

theorem lastCell (b : Bool) (i : Nat) (h : i<width m) :
    ((code m n).data (tape b))[i]?=some
      (if i+1=width m then b else setup m n (site n+1+↑i)) := by
  rw [List.getElem?_eq_getElem (by simpa only [code,List.length_ofFn] using h)]
  simp only [code,List.getElem_ofFn,show pick (tape b)=b from rfl]
  rw [singleton,trial,length]
  by_cases p : i+1=width m
  · rw [if_pos (by omega),if_pos p]
  rw [if_neg (by omega),if_neg p]

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Lane
