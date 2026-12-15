import Rule30.CompassQueueFlareGroveBlocks

/-! One full generation consumes *all* old letters and appends
a longer prefix followed by a fresh copy of the complete flag list. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Grove
open Pulse (Word)
open CTS (Program Config initial next halted)
open Focus.Path (state plus)

def stem : Nat → Word
  | 0 => []
  | n+1 => triple ++ stem n

def rack : Word → Word
  | [] => []
  | b::w => flag b ++ rack w

theorem stemAdd (n m : Nat) : stem (n+m)=stem n++stem m := by
  induction n with
  | zero => simp [stem]
  | succ n ih => rw [Nat.succ_add,stem,stem,ih,List.append_assoc]

theorem rackAdd (w v : Word) : rack (w++v)=rack w++rack v := by
  induction w with
  | nil => rfl
  | cons b w ih => simp only [List.cons_append,rack,ih,List.append_assoc]

theorem stemLength (n : Nat) : (stem n).length=3*n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [stem,triple,ih];omega

theorem rackLength (w : Word) : (rack w).length=6*w.length := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [rack,flag,ih];omega

theorem oneChunk (w : Word) :
    Path (home (chunk++w)) 6 (home (w++expand)) := by
  rw [chunk,List.append_assoc]
  have h := grow (triple++w)
  rw [List.append_assoc] at h
  exact h.nextPath (cross _)

theorem pairs (n : Nat) (w : Word) :
    Path (home (stem (2*n)++w)) (6*n) (home (w++stem (3*n))) := by
  induction n generalizing w with
  | zero =>
    simp only [Nat.mul_zero,stem,List.nil_append,List.append_nil]
    exact Path.empty _
  | succ n ih =>
    rw [show 2*(n+1)=2*n+2 by omega,stem,stem,List.append_assoc,List.append_assoc,
        ←List.append_assoc triple triple,show 6*(n+1)=6+6*n by omega]
    apply (oneChunk _).nextPath
    rw [List.append_assoc,show 3*(n+1)=3+3*n by omega,stemAdd]
    have g := ih (w++expand)
    rw [List.append_assoc] at g
    exact g

theorem flags (w u : Word) :
    Path (home (rack w++u)) (6*w.length) (home (u++rack w)) := by
  induction w generalizing u with
  | nil =>
    simp only [List.length_nil,Nat.mul_zero,rack,List.nil_append,List.append_nil]
    exact Path.empty _
  | cons b w ih =>
    have f : ∀ v, Path (home (flag b++v)) 6 (home (v++flag b)) := by
      cases b
      · exact copyLow
      · exact copyHigh
    rw [List.length_cons,show 6*(w.length+1)=6+6*w.length by omega,
        rack,List.append_assoc]
    apply (f _).nextPath
    rw [List.append_assoc,←List.append_assoc u]
    exact ih _

theorem sweep (n : Nat) (w : Word) :
    Path (home (stem (2*n)++rack w)) (6*(n+w.length))
      (home (stem (3*n)++rack w)) := by
  rw [Nat.mul_add]
  exact (pairs n _).nextPath (flags w _)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Grove
