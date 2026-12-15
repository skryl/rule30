import Rule30.ForwardLoomBalanceGap
import Rule30.ForwardLoomRigidityTrace

/-! The last 635 ticks of an equal or late comparison all use
the same upper pairs. A forward finite word check certifies the
unique way they can precede the zero gap. -/
namespace Rule30.ForwardLoom.Balance
open Weave (pair)
open Scale (mark)
open Watched.Control.Motion.Vault.Ray (hop hop_bit)

def roof (d : Nat) := pair (648-d)
def push (z d : Nat) := hop (z+2^1223*roof d)%2^1223
def missed (z d : Nat) := z>>>(547+d)%2^40≠mark%2^40

instance (z d : Nat) : Decidable (missed z d) := by unfold missed;infer_instance

def check : Nat → Nat → Bool
  | 0,z => z==0
  | d+1,z => decide (z<2^1223) && decide (missed z (d+1)) &&
      check d (push z (d+1))

def opening : Nat :=
  0x2f096390adddd002a4d3f00b5a221a922a8d921dd2fab04f40bb77053886df7383f8c422cd96498a48d54765bfe9794f8a508219b8ed79de2a11aeb69ec862b9593dfe9dd496a160dfa6b9eb7fd0240313abd32b4c0ff0e5ec0fdab9d1191481a5118ded62562127179860d5ebbeee7eea1075eda40fbb2784590be76bc61db3e989679372791c871ab578926b23b64e26e8f32066b1f4e9d8

set_option maxRecDepth 7000 in
theorem checked : check 635 opening=true := by decide +kernel

private theorem unwind (z q k : Nat) (e : z<2^k) :
    Rigidity.prev (hop (z+2^k*q)%2^k) k q=z+2^k*q := by
  have g := Rigidity.backward (z+2^k*q) (hop (z+2^k*q)%2^k) k (by
    intro i hi
    rw [Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and])
  rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),Nat.div_eq_of_lt e,Nat.zero_add] at g
  exact g

set_option exponentiation.threshold 1500 in
theorem unique {u v d : Nat} (f : u<2^1223) (g : v<2^1223)
    (h : push u d=push v d) : u=v := by
  have z := congrArg (fun x => Rigidity.prev x 1223 (roof d)) h
  dsimp only [push] at z
  rw [unwind _ _ _ f,unwind _ _ _ g] at z
  exact Nat.add_right_cancel z

theorem complete (v : Nat → Nat) (a : v 0=0) (l : ∀d,v d<2^1223)
    {D z : Nat} (h : ∀ d<D,push (v (d+1)) (d+1)=v d) (e : check D z=true) :
    v D=z ∧ ∀d≤D,0<d → missed (v d) d := by
  induction D generalizing z with
  | zero =>
    rw [check,beq_iff_eq] at e
    exact ⟨a.trans e.symm,by intro d h g;omega⟩
  | succ n ih =>
    rw [check,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at e
    obtain ⟨u,f⟩ := ih (fun d g => h d (by omega)) e.2
    have p := unique (l _) e.1.1 ((h n (by omega)).trans u)
    refine ⟨p,?_⟩
    intro d r q
    by_cases b : d=n+1
    · rw [b,p]
      exact e.1.2
    exact f _ (by omega) q

end Rule30.ForwardLoom.Balance
