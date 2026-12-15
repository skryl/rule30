import Rule30.TransitFetchCheck

/-!
The next flag is the actual write on the left-moving path.
Testing equality of two arbitrarily long binary words is the case
where all targets start low and the initial flag is high.
-/
namespace Rule30.Transit.Fetch
open Ruler (frame)
open Spool (wire)

abbrev Tests := Nat → Check

def flags (v : Tests) (b : Bool) : Nat → Bool
  | 0 => b
  | i+1 => (v i).update (flags v b i)

def scan (v : Tests) (i : Nat) := (v (i/4)).cells (i%4)

variable {v : Tests} {i n k : Nat} {x : Row} {z : Nat → Bool}

theorem stage (h : Ready x z k) (u : ∀ j<4*n, z j=scan v j)
    (b : 4*n≤k) (l : i<n) : (v i).Trace (launch x (2*i)) := by
  apply applyCheck
  apply placed
  apply h.split (by omega)
  intro j g
  rw [u _ (by omega),scan,show (2*(2*i)+j)/4=i by omega,
    show (2*(2*i)+j)%4=j by omega]

theorem twice (x : Row) (i : Nat) :
    launch x (2*(i+1)) (-2)=frame (launch x (2*i)) 2 (-6) := by
  rw [later,launch,show 2*(i+1)=2*i+2 by omega]
  congr 1
  omega

theorem result (h : Ready x z k) (u : ∀ j<4*n, z j=scan v j)
    (b : 4*n≤k) (l : i≤n) :
    launch x (2*i) (-2)=flags v (x (-2)) i := by
  induction i with
  | zero => simp [launch,Ruler.origin,flags]
  | succ i ih =>
    have g := stage h u b l
    rw [twice,g.2.2.2.2,ih (by omega),flags]

def equal (u v : Nat → Bool) : Tests := fun i => ⟨false,u i,v i⟩

theorem compared (p q : Nat → Bool) (b : Bool) (n : Nat) :
    flags (equal p q) b n=true ↔ b=true ∧ ∀ i<n, p i=q i := by
  induction n with
  | zero => simp [flags]
  | succ n ih =>
    rw [flags,Check.update]
    simp only [equal,Bool.false_xor,Bool.and_eq_true,beq_iff_eq] at *
    rw [ih,Nat.forall_lt_succ_right]
    exact and_assoc

end Rule30.Transit.Fetch
