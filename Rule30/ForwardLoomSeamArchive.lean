import Rule30.ForwardLoomSeamRay

/-! One observed cell every twenty sites recovers every reached
optional write, in order. The reference value for a cell depends
only on the earlier answers, never on the unread suffix. -/
namespace Rule30.ForwardLoom.Seam

def mask (s : Nat) (u : Word) := seen u [false] s (site s u)
def probe (x : Row) (s : Nat) (u : Word) :=
  x (site s u) ^^ mask s u

def history (x : Row) (s : Nat) : Nat → Word
  | 0 => []
  | i+1 =>
    let u := history x s i
    u++[probe x s u]

def extent (x : Row) (s : Nat) :=
  x (7+↑s)=true ∧ ∀i>(7:Int)+↑s,x i=false

def spanTo (x : Row) : Nat → Nat
  | 0 => 0
  | k+1 => if x (7+↑(k+1:Nat)) then k+1 else spanTo x k

theorem position (w : Word) (s : Nat) : extent (run (seed w) s) s := by
  induction s with
  | zero =>
    refine ⟨rfl,fun i l => ?_⟩
    change Watched.Control.build _ 106 i=false
    rw [Watched.Control.build,if_neg (by omega)]
    exact Nat.testBit_lt_two_pow (by
      have a : 2^7≤(2:Nat)^(i-1).toNat := Nat.pow_le_pow_right (by decide) (by omega)
      exact Nat.lt_of_lt_of_le (by decide) a)
  | succ s ih =>
    rw [extent,run,show (7:Int)+↑(s+1:Nat)=7+s+1 by omega]
    constructor
    · rw [step,show (7:Int)+↑s+1-1=7+↑s by omega,ih.1,
        ih.2 _ (by omega),ih.2 _ (by omega)];rfl
    intro i l
    rw [step,ih.2 _ (by omega),ih.2 _ (by omega),ih.2 _ (by omega)]
    rfl

theorem extent.endAt {x : Row} {s m : Nat} (h : extent x s) (l : s≤m) :
    spanTo x m=s := by
  induction m with
  | zero => simp [spanTo,show s=0 by omega]
  | succ m ih =>
    rw [spanTo]
    by_cases e : s=m+1
    · subst s;rw [h.1];rfl
    rw [h.2 _ (by omega)]
    exact ih (by omega)

variable {u : Word} {q : Bool} {n : Nat} (h : Prefix u q n)
include h

theorem Prefix.readBit (v : Word) {s : Nat} (l : readTime u≤s) :
    probe (seen u v s) s u=arg v := by
  have f := (h.ray v [false] l).2
  change _=mask s u ↔ arg v=false at f
  unfold probe
  cases a : arg v <;> rw [a] at f
  · rw [f.mpr rfl];simp
  have k := mt f.mp (by decide)
  revert k
  cases seen u v s (site s u) <;> cases mask s u <;> decide

theorem Prefix.catalogue (v : Word) {s : Nat} (l : 20*u.length≤s) :
    history (seen u v s) s u.length=u := by
  induction h generalizing v with
  | empty => rfl
  | @snoc u q n b h e ih =>
    rw [List.length_append,List.length_singleton] at l
    rw [List.length_append,List.length_singleton,history]
    have a : seen (u++[b]) v s=seen u (b::v) s := by
      rw [seen,seen,List.append_assoc,List.singleton_append]
    rw [a,ih _ (by omega),h.readBit _ (by unfold readTime;omega)]
    rfl

end Rule30.ForwardLoom.Seam
