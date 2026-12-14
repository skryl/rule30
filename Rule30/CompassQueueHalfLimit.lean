import Rule30.CompassQueueHalfSource
import Rule30.CompassRingColorUpper

/-!
Every two distinct prefixes (1000)^m and (1000)^n can be separated
by a common extension, itself a power of the same block. This excludes
a finite tape automaton and a single finite Ring record-colour receiver
even if the output on all other inputs is unconstrained.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Half
open CTS (initial next)
open Ring.Peak

theorem between {k n : Nat} (a : 2^k<n) (b : n<2^(k+1)) : ¬power n := by
  rintro ⟨j,rfl⟩
  rcases Nat.lt_or_ge k j with h|h
  · exact Nat.not_le.mpr b (Nat.pow_le_pow_right (by decide) h)
  exact Nat.not_le.mpr a (Nat.pow_le_pow_right (by decide) h)

def language (w : List Bool) := Halts next target.marked (initial program w)

theorem separate {m n : Nat} (h : m<n) :
    ∃ z, ¬language (tape (m+z)) ∧ language (tape (n+z)) := by
  have e : n<2^n := Nat.lt_two_pow_self
  refine ⟨2^n-m,?_,?_⟩
  · rw [language,source]
    exact fun u => u.2 ⟨n,by omega⟩
  rw [language,source]
  exact ⟨by omega,between (k:=n) (by omega) (by rw [Nat.pow_succ];omega)⟩

theorem nonregular {L : List Bool → Prop} (labels : ∀ n, L (tape n) ↔ language (tape n)) :
    ¬Color.regular L := by
  rintro ⟨S,⟨count⟩,start,step,flag,ok⟩
  let pos (n : Nat) := (tape n).foldl step start
  have distinguish (m n : Nat) (lt : m<n) (eq : pos m=pos n) : False := by
    obtain ⟨z,u,v⟩ := separate lt
    rw [←labels,←ok,join,List.foldl_append] at u v
    unfold pos at eq
    rw [eq] at u
    exact u v
  suffices count.size+1≤count.size by omega
  apply Triad.numbers (fun i => count.index (pos i)) _ _ (fun i _ => count.below _)
  intro i j _ _ eq
  have e := count.distinct _ _ eq
  rcases Nat.lt_trichotomy i j with h|h|h
  · exact False.elim (distinguish i j h e)
  · exact h
  exact False.elim (distinguish j i h e.symm)

theorem oneReceiver {L : List Bool → Prop} (labels : ∀ n, L (tape n) ↔ language (tape n)) :
    ¬Color.observable L :=
  fun g => nonregular labels (Color.upper g)

theorem markedNonregular : ¬Color.regular language := nonregular (fun _ => Iff.rfl)

end Rule30.Rotor.Front.Pair.Compass.Queue.Half
