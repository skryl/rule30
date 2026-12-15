import Rule30.CompassBellCrestTempoFieldCarryRecurTag

/-! The complemented input bit in each padding word ensures that
the length of the first generated tape depends only on input length. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Recur.Tag
open Pulse (Word)

def input (w : Word) := w.flatMap data++(tail++w.flatMap pad)
def stage (w : Word) := w.flatMap piece++(guide++w.flatMap fill)
def start (w : Word) := cfg 0 (input w)
def first (w : Word) := 64*w.length+32
def second (w : Word) := 32*w.length+40
def begin (w : Word) := first w+second w

theorem exchange (f g : Bool → Word)
    (h : ∀b v,Path (cfg 0 (f b++v)) 32 (cfg 0 (v++g b))) (w v : Word) :
    Path (cfg 0 (w.flatMap f++v)) (32*w.length) (cfg 0 (v++w.flatMap g)) := by
  induction w generalizing v with
  | nil => simp [Path,go,iterateSource]
  | cons b w ih =>
    have p := ih (v++g b)
    rw [←List.append_assoc] at p
    have r := (h b (w.flatMap f++v)).then p
    rw [List.length_cons,show 32*(w.length+1)=32+32*w.length by omega]
    simpa only [List.flatMap_cons,List.append_assoc] using r

theorem dataStep (b : Bool) (v : Word) :
    Path (cfg 0 (data b++v)) 32 (cfg 0 (v++piece b)) := by
  have h := pass 0 (data b) v (by cases b <;> decide)
  rw [show batch 0 (data b)=piece b by cases b <;> decide,
    show (data b).length=32 by cases b <;> decide] at h
  exact h

theorem padStep (b : Bool) (v : Word) :
    Path (cfg 0 (pad b++v)) 32 (cfg 0 (v++fill b)) := by
  have h := pass 0 (pad b) v (by cases b <;> decide)
  rw [show batch 0 (pad b)=fill b by cases b <;> decide,
    show (pad b).length=32 by cases b <;> decide] at h
  exact h

theorem tailStep (v : Word) :
    Path (cfg 0 (tail++v)) 32 (cfg 0 (v++guide)) := pass 0 tail _ (by decide)

theorem write (w : Word) : Path (start w) (first w) (cfg 0 (stage w)) := by
  have p := exchange data piece dataStep w (tail++w.flatMap pad)
  rw [List.append_assoc] at p
  have r := p.then (tailStep _)
  rw [List.append_assoc] at r
  have s := r.then (exchange pad fill padStep w (w.flatMap piece++guide))
  rw [List.append_assoc,show 32*w.length+32+32*w.length=first w by unfold first;omega] at s
  exact s

theorem lengths (w : Word) :
    (input w).length=first w ∧ (stage w).length=second w := by
  induction w with
  | nil => exact ⟨rfl,rfl⟩
  | cons b w ih =>
    simp only [input,stage,first,second,List.length_cons,List.flatMap_cons,List.length_append]
      at ih ⊢
    cases b <;> simp only [data,pad,piece,fill,Bool.false_eq_true,↓reduceIte,
      List.length_append,List.length_nil,List.length_cons,z,List.length_replicate] <;> omega

theorem zAdd (m n : Nat) : z (m+n)=z m++z n := by
  induction m with
  | zero => rw [Nat.zero_add];rfl
  | succ m ih =>
    rw [Nat.succ_add,show z (m+n+1)=false::z (m+n) by rfl,ih]
    rfl

theorem quietTail (w : Word) : w.flatMap fill=z (w.flatMap fill).length := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [List.flatMap_cons,List.length_append,zAdd,←ih]
    cases b <;> rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Recur.Tag
