import Rule30.ForwardLoomAlternating
import Rule30.ForwardLoomToggleResult

/-! The actual marked generations and a parser for the two fields.
The parser uses only the counts of aligned triples around the separator. -/
namespace Rule30.ForwardLoom.Alternating
open Rotor.Front.Pair.Compass
open Triad (Word P State Clear marked)
open Trim (exampleCode lift)
open Toggle (mark allows)

def wins (n m : Nat) (b : Bool) := n<m ∨ n=m ∧ b=mark n

theorem reduce (n m : Nat) (b : Bool) : wins (n+1) (m+1) b ↔ wins n m (!b) := by
  unfold wins mark
  cases b <;> simp <;> omega

theorem initial (n m : Nat) : wins n m false ↔ allows n m := by
  unfold wins allows mark
  simp
  omega

theorem yes {n m : Nat} {b : Bool} (h : wins n m b) :
    Triad.First exampleCode (state n m b) (n+1) := by
  induction n generalizing m b with
  | zero =>
    cases m with
    | zero =>
      have g : b=false := (h.resolve_left (by omega)).2
      subst b
      exact ⟨clean _ _ _,tieOn⟩
    | succ m => exact ⟨clean _ _ _,oneSide m b⟩
  | succ n ih =>
    cases m with
    | zero => dsimp [wins] at h;omega
    | succ m =>
      rw [Triad.First,descend]
      exact ⟨clean _ _ _,ih ((reduce n m b).mp h)⟩

theorem no {n m : Nat} {b : Bool} (h : ¬wins n m b) : ¬reach (state n m b) := by
  induction n generalizing m b with
  | zero =>
    cases m with
    | zero =>
      have g : b=true := by
        cases b
        · exact False.elim (h (.inr ⟨rfl,rfl⟩))
        rfl
      subst b
      rw [next (clean 0 0 true),tieOff.1]
      exact fixed _ (by unfold Clear;decide) tieOff.2
    | succ m => exact False.elim (h (.inl (by omega)))
  | succ n ih =>
    cases m with
    | zero => exact blocked n b
    | succ m =>
      rw [next (clean _ _ _),descend]
      exact ih (mt (reduce n m b).mpr h)

theorem first {n m : Nat} (h : allows n m) :
    Trim.event (tape n m) (n+1) ∧ ∀ i≤n, ¬Trim.event (tape n m) i := by
  have a := yes ((initial n m).mpr h)
  constructor
  · rw [generation]
    have e := a.before (Nat.le_refl _)
    rw [Nat.sub_self,Triad.First] at e
    exact e
  intro i hi
  rw [generation]
  have e := a.before (by omega : i≤n+1)
  rw [show n+1-i=n-i+1 by omega,Triad.First] at e
  exact e.1

theorem markedIff (n m : Nat) : Trim.fires (tape n m) ↔ allows n m := by
  rw [Trim.markedIff]
  constructor
  · rintro ⟨i,h⟩
    exact Classical.byContradiction (fun g => no (mt (initial n m).mp g)
      ⟨i,(generation n m i).mp h⟩)
  exact fun h => ⟨_,(first h).1⟩

theorem powers (n m : Nat) : Shutter.fields (tape n m)=(2*4^n,2*4^m) := by
  rw [tape,Shutter.parse,(sizes n m false).1,(Trim.liftFacts _).2.1,(sizes n m false).2]
  congr 1
  omega

private theorem log (n : Nat) : (2*4^n:Nat).log2/2=n := by
  have e : 2*4^n=2^(2*n+1) := by rw [Nat.pow_succ,Nat.pow_mul,Nat.mul_comm]
  rw [e]
  have y : 2^(2*n+1)≠0 := Nat.ne_of_gt (Nat.two_pow_pos _)
  have a := (Nat.le_log2 y).mpr (Nat.le_refl _)
  have b := (Nat.log2_lt y).mpr (by
    rw [Nat.pow_succ];omega : 2^(2*n+1)<2^(2*n+1+1))
  omega

theorem parse (n m : Nat) : Shutter.read (tape n m)=(n,m) := by
  rw [Shutter.read,powers]
  dsimp only
  rw [log,log]

end Rule30.ForwardLoom.Alternating
