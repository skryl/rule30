import Rule30.TransitLagBasis
import Rule30.TransitAdmissible

/-!
Read all the current bits and advance the entire register one beat.
The update at address n is an XOR controlled by the n lower bits. Its
full mixed Boolean difference is one at every arity. Earlier bits may
be data or instruction selectors and the same holds for the target.
-/
namespace Rule30.Transit.Lag
open Arithmetic (Tape Agree Transform Unitriangular)
open Ruler.Tapped.Flow (Bits Digital word)
open Controlled (Small)
open Controlled.Exact (delta small_delta)
open Integrals (flip)

def full : Nat → Controlled.Test → Controlled.Test
  | 0, u => u
  | n+1, u => full n (delta n u)

def lookup (f g : Bits) (n : Nat) : Controlled.Test :=
  fun a => Capture.Relation.test f g n 0 (word a n)

def advance (f : Bits) : Transform := fun a n => a n ^^ lookup f f n a

variable {f g : Bits} {n : Nat} {u : Controlled.Test}

theorem lookup.low (f g : Bits) (n : Nat) : Small n (lookup f g n) := by
  intro a b h
  rw [lookup,lookup]
  congr 1
  rw [word,word]
  congr 1
  funext i
  exact h i i.isLt

theorem lookup.toggles (p : Digital f) (q : Digital g) (n t : Nat) :
    lookup f g n (f t) = Capture.Relation.delta g n t :=
  Capture.Relation.current f g n p q t 0

theorem advance.unit (f : Bits) : Unitriangular (advance f) := by
  intro a b i h
  rw [advance,advance,lookup.low f f i a b h]
  exact (show ∀ a b c : Bool, ((a ^^ c) ^^ (b ^^ c))=(a ^^ b) by decide) _ _ _

theorem advance.follows (p : Digital f) (t : Nat) : advance f (f t)=f (t+1) := by
  funext i
  rw [advance,lookup.toggles p p,Capture.Relation.delta]
  rw [← Bool.xor_assoc,Bool.xor_self,Bool.false_xor]

private theorem sample (p : Digital f) (s : Small (n+1) u) :
    (fun t => delta n u (f t)) = Time.diff (fun t => u (f t)) (2^n) := by
  funext t
  have e : Agree (n+1) (flip (f t) n) (f (t+2^n)) := by
    intro i lt
    by_cases eq : i=n
    · subst i;rw [p];simp [Integrals.flip]
    simpa [Integrals.flip,eq] using (p.stable (by omega : i<n) t 1).symm
  rw [delta,s _ _ e,Time.frobenius]
  exact Bool.xor_comm _ _

theorem evaluate (p : Digital f) (s : Small n u) (t : Nat) :
    full n u (f t) = Time.diff (fun k => u (f k)) (2^n-1) t := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    have pos := Nat.two_pow_pos n
    rw [full,ih (small_delta s),sample p s,← Time.diff_add,Nat.pow_succ,
      show 2^n+(2^n-1)=2^n*2-1 by omega]

theorem lookup.odd (p : Digital f) (q : Digital g) (n : Nat) :
    full n (lookup f g n) (f 0) = true := by
  have e : (fun t => lookup f g n (f t)) = Capture.Relation.delta g n :=
    funext (lookup.toggles p q n)
  rw [evaluate p (lookup.low f g n),e,top q]

end Rule30.Transit.Lag
