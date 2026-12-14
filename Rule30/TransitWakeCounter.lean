import Rule30.TransitWakeReceive

/-!
At release the answer is literally the high bit of an independently
loaded register. A single transition on all these raw bits applies
every four ticks from then on. Neither the initial answer nor the
register contents nor the gate list occurs in that transition.
Further protected bits become available above the loaded word.
-/
namespace Rule30.Transit.Wake
open Carrier (ray Agree)
open Arithmetic (Tape iterate Transform)

def data (z : Row) (q k : Nat) := ray z (4*q) (site k)
def loadedWord (v : Tape) (i : Nat) (b : Bool) : Tape := fun k => if k=i then b else v k
def update4 (n : Nat) : Transform := Lag.advance (phase seed (n+7))

variable {z : Row} {n i s : Nat} {v : Tape} {b : Bool}

theorem Written.align (h : Written z n i v b) :
    ∃ r, wait (clock i)≤n+7+4*r ∧ Agree (site i) z (ray seed (n+7+4*r)) := by
  let k := choose seed (n+7) i v
  have l : wait (clock i)≤n+7+4*k := choose.late ..
  have g := seed.mark.target (n+7) i v
  have pre : Agree (site i-1) z (target n i v) := h.lower
  by_cases hit : z (site i)=target n i v (site i)
  · refine ⟨k,l,fun j u => ?_⟩
    by_cases last : j=site i
    · subst j;exact hit
    exact pre j (by omega)
  have pos := Nat.two_pow_pos i
  refine ⟨k+2^i,by omega,?_⟩
  have eq : ray seed (n+7+4*(k+2^i))=ray (target n i v) (clock i) := by
    rw [Nat.mul_add,← Nat.add_assoc,Carrier.add];rfl
  rw [eq]
  intro j u
  by_cases last : j=site i
  · subst j
    exact (show ∀ a b c : Bool, a≠b → c≠b → a=c by decide) _ _ _ hit g.mismatch
  have f : j≤site i-1 := by omega
  exact (pre _ f).trans (g.before _ f).symm

theorem Written.encodes (h : Written z n i v b) :
    ∃ r, ∀ q, Arithmetic.Agree (i+1) (data z q) (phase seed (n+7) (r+q)) := by
  obtain ⟨r,l,a⟩ := h.align
  refine ⟨r,fun q k u => ?_⟩
  have le : k≤i := by omega
  have z₀ : site k≤site i := by
    rcases Nat.eq_or_lt_of_le le with e|lt
    · subst k;exact Int.le_refl _
    exact Int.le_of_lt (seed.mark.lower lt)
  have low : wait (clock k)≤n+7+4*(r+q) := Nat.le_trans (wait.mono le) (by omega)
  rw [data,a.after _ _ z₀,← Carrier.add,seed.mark.actual _ _ _ low,Nat.mul_add,← Nat.add_assoc]
  rfl

theorem Written.compute (h : Written z n i v b) (q : Nat) :
    Arithmetic.Agree (i+1) (data z q) (iterate (update4 n) q (loadedWord v i b)) := by
  obtain ⟨r,a⟩ := h.encodes
  induction q with
  | zero =>
    intro k l
    rw [data,Nat.mul_zero,start,iterate,id_eq,loadedWord]
    split
    next e => subst k;exact h.value
    exact (h.word _ (by omega)).1
  | succ q ih =>
    have f := (Lag.advance.unit (phase seed (n+7))).preserve
      (show Arithmetic.Agree (i+1) (phase seed (n+7) (r+q)) (iterate (update4 n) q (loadedWord v i b))
        from fun k l => (a q k l).symm.trans (ih k l))
    rw [Lag.advance.follows (seed.mark.digital _),Nat.add_assoc] at f
    exact fun k l => (a (q+1) k l).trans (f k l)

theorem Mark.wide (h : Mark z s) (m first : Nat) (w : Tape) :
    ∃ q, first≤q ∧ ∀ k j, j<m →
      ray z (4*(q+2^m*k)) (address z j)=w j := by
  obtain ⟨q,_,eq⟩ := Lag.assign (h.digital 0) m w
  let b := max first (wait (clock m))
  have low := Wake.late m q b
  refine ⟨q+2^m*b,by unfold b at *;omega,fun k j l => ?_⟩
  have p := eq (b+k) j l
  have a : wait (clock j)≤0+4*(q+2^m*(b+k)) := by
    apply Nat.le_trans (wait.mono (Nat.le_of_lt l))
    rw [Nat.mul_add (2^m) b k]
    unfold b at *
    omega
  rw [h.actual _ _ _ a,Nat.zero_add,Nat.mul_add (2^m) b k,← Nat.add_assoc] at p
  exact p

end Rule30.Transit.Wake
