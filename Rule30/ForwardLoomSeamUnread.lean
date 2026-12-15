import Rule30.ForwardLoomSeamArchive

/-! The unused frames can be read straight from the western half.
This decoder is passive. It can read beyond the eventual alarm. -/
namespace Rule30.ForwardLoom.Seam
open Watched Watched.Control

def west (x : Row) : Rail := fun i => x (-↑i)

def pull (y : Rail) : Rail
  | 0 => localRule (y 1) (y 0) false
  | i+1 => localRule (y (i+2)) (y (i+1)) (y i)

private theorem remove (a b c : Bool) : localRule (localRule a b c) b c=a := by
  cases a <;> cases b <;> cases c <;> rfl

theorem unshove (y : Rail) (c : Bool) : pull (shove y c)=y := by
  funext i
  cases i with
  | zero => exact remove _ c false
  | succ i => exact remove _ (shove y c (i+1)) (shove y c i)

def drop (y : Rail) : Nat → Rail
  | 0 => y
  | s+1 => drop (pull y) s

def more (y : Rail) := drop y 6 0
def remaining (y : Rail) : Nat → Word
  | 0 => []
  | n+1 =>
    let z := drop y 20
    if more z then drop y 4 0::remaining z n else []

theorem cutting (b : Bool) (s : Word) :
    let y := tape (op 3++frame b++s)
    drop y 4 0=b ∧ more y=true ∧ drop y 20=tape s := by
  cases b <;> simp only [more,frame,op,List.replicate_succ,List.replicate_zero,
    List.append_assoc,List.cons_append,List.nil_append,drop,tape,unshove,head] <;> decide

theorem extra (v : Word) : more (tape (script v))=true := by
  cases v with
  | nil => exact (cutting true []).2.1
  | cons b w =>
    rw [shape,restBits,←List.append_assoc]
    exact (cutting b (script w)).2.1

theorem done : more (tape [])=false := by
  rw [show tape []=tape (op 5++op 3) from Watched.Control.expose []]
  simp only [more,op,List.replicate_succ,List.replicate_zero,List.cons_append,List.nil_append,
    drop,tape,unshove,head]

theorem future (v : Word) (m : Nat) (h : v.length≤m) :
    remaining (tape (script v)) m=v := by
  induction v generalizing m with
  | nil =>
    cases m with
    | zero => rfl
    | succ m =>
      have a : drop (tape (script [])) 20=tape [] := (cutting true []).2.2
      rw [remaining,a,done];rfl
  | cons b v ih =>
    cases m with
    | zero => simp at h
    | succ m =>
      rw [shape,restBits,←List.append_assoc,remaining]
      obtain ⟨a,_,d⟩ := cutting b (script v)
      rw [a,d,extra,if_pos rfl,ih _ (by simpa using h)]

theorem located (v : Word) (r : Nat) :
    west (machine v r)=tape (script v) := by
  funext i
  exact Watched.Control.left _ _ _

theorem Prefix.unread {u : Word} {q : Bool} {n : Nat} (h : Prefix u q n)
    (v : Word) {m : Nat} (l : v.length≤m) :
    remaining (west (seen u v (20*u.length))) m=v := by
  obtain ⟨r,_,f⟩ := h.station
  rw [seen,(f v).eq,located,future _ _ l]

end Rule30.ForwardLoom.Seam
