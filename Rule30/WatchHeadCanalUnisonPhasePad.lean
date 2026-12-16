import Rule30.WatchHeadCanalUnisonPhase

/-! Left-padding either operand by complete groups of five Xs
preserves the two-sweep FIFO. Choose many distinguishable operands
whose lengths differ by at most four. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Unison
open Compass.Pulse (Word)
open ForwardLoom.Bobbin.Fifo.Depth (bitPrefix bitSuffix eqBits)
namespace Phase

def padding (k : Nat) : Word := List.replicate (5*k) false

theorem neutral (k : Nat) (u : Word) (r : ForwardLoom.Bobbin.Fifo.Digit) :
    ForwardLoom.Bobbin.Fifo.count r (padding k++u)=ForwardLoom.Bobbin.Fifo.count r u := by
  induction k with
  | zero => simp [padding]
  | succ k ih =>
    have g : padding (k+1)=[false,false,false,false,false]++padding k := by
      rw [padding,padding,Nat.mul_succ,List.replicate_succ,List.replicate_succ,List.replicate_succ,
        List.replicate_succ,List.replicate_succ]
      rfl
    rw [g,List.append_assoc]
    have e : r+1+1+1+1+1=r :=
      (show ∀x : ForwardLoom.Bobbin.Fifo.Digit,x+1+1+1+1+1=x by decide) r
    change ForwardLoom.Bobbin.Fifo.count (r+1+1+1+1+1) (padding k++u)=_
    rw [e,ih]

theorem padded (u v : Word) (i j : Nat) :
    stops ((padding i++u)++(padding j++v)) ↔ stops (u++v) := by
  have h (w : Word) :
      stops w ↔ ForwardLoom.Bobbin.Fifo.drains (ForwardLoom.Bobbin.Fifo.count 1 w) := by
    exact (ForwardLoom.Bobbin.Fifo.halt (input w)).trans
      ((ForwardLoom.Bobbin.Fifo.Depth.drop _ 2).trans (by
        rw [show ForwardLoom.Bobbin.Fifo.turns
          (ForwardLoom.Bobbin.Fifo.scan 0 (input w)) 2=
           ForwardLoom.Bobbin.Fifo.count 1 w from ForwardLoom.Bobbin.Fifo.transduction w]))
  rw [h,h,List.append_assoc,neutral,ForwardLoom.Bobbin.Fifo.count.append,neutral,
    ForwardLoom.Bobbin.Fifo.count.append u v]

def cap : Nat → Nat
  | 0 => (bitPrefix 0).length
  | k+1 => max (cap k) (bitPrefix (k+1)).length

theorem room {i k : Nat} (h : i≤k) : (bitPrefix i).length≤cap k := by
  induction k with
  | zero => rw [show i=0 by omega,cap];exact Nat.le_refl _
  | succ k ih =>
    rw [cap]
    by_cases e : i=k+1
    · rw [e];exact Nat.le_max_right ..
    exact Nat.le_trans (ih (by omega)) (Nat.le_max_left ..)

def add (d k i : Nat) := d+(cap k-(bitPrefix i).length)/5
def left (d k i : Nat) := padding (add d k i)++bitPrefix i
def right (d k i : Nat) := padding (add d k i)++bitSuffix i

theorem test (d k i j : Nat) : stops (left d k i++right d k j) ↔ i=j :=
  (padded _ _ _ _).trans (eqBits i j)

theorem lengths (d k i : Nat) (l : i≤k) :
    let m := (left d k i).length
    d≤m ∧ m≤5*d+cap k ∧ 5*d+cap k≤m+4 ∧ (right d k i).length=m+4 := by
  have h := room l
  have e : (bitSuffix i).length=(bitPrefix i).length+4 := by
    rw [bitSuffix,List.length_append]
    rfl
  simp only [left,right,add,padding,List.length_append,List.length_replicate,e]
  omega

theorem finitePigeon (n : Nat) (f : Nat → Fin n) :
    ¬∀i≤n,∀j≤n,f i=f j → i=j := by
  induction n with
  | zero => exact Fin.elim0 (f 0)
  | succ n ih =>
    intro a
    have h (i : Nat) (l : i≤n) : (f (i+1)).val≠(f 0).val := by
      intro e
      have := a _ (by omega : i+1≤n+1) 0 (by omega) (Fin.ext e)
      omega
    let g : Nat → Fin n := fun i =>
      let j := min i n
      ⟨if (f (j+1)).val<(f 0).val then (f (j+1)).val else (f (j+1)).val-1,
        by have := h j (Nat.min_le_right _ _);split <;> omega⟩
    apply ih g
    intro i u j v e
    have b := congrArg Fin.val e
    have c := h i u
    have d := h j v
    have r : f (i+1)=f (j+1) := by
      apply Fin.ext
      simp only [g,Nat.min_eq_left u,Nat.min_eq_left v] at b
      split at b <;> split at b <;> omega
    exact Nat.succ.inj (a _ (by omega) _ (by omega) r)

end Phase
end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Unison
