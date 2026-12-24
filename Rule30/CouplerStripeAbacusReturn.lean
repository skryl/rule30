import Rule30.CouplerStripeAbacusRepair

/-! Restore eight consecutive pairs. Both the first time of that
event and a fixed triple of cells in its row distinguish the eight
possible low residues. -/
namespace Rule30.WriteChain.Abacus
open Strip Halo
open Rule30.Coupler
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def reset (x : Row) (i : Nat) := ∀j : Nat,j<17 → stage x i j=stripe (2*↑i+↑j)
def Return (x : Row) (i t : Nat) :=
  (∀u<t,¬reset (run x u) i) ∧ reset (run x t) i
def tag (x : Row) (i : Nat) := decode (stage x i 18) (stage x i 29) (stage x i 34)

private theorem shortStripe :
    ∀j : Fin 17,(87381:Nat).testBit j.val=stripe j.val := by decide +kernel

private theorem stripeBit (j i : Nat) (l : j<17) :
    (87381:Nat).testBit j=stripe (2*↑i+↑j) := by
  rw [show (87381:Nat).testBit j=stripe j from shortStripe ⟨j,l⟩]
  simp [stripe]
  omega

private theorem shortReset {x : Row} {i z : Nat}
    (h : ∀j<17,stage x i j=z.testBit j) : reset x i ↔ stripe17 z := by
  constructor
  · intro l
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_mod_two_pow]
    by_cases q : j<17
    · rw [decide_eq_true q,Bool.true_and,←h j q,l _ q,stripeBit _ i q]
    rw [decide_eq_false q,Bool.false_and]
    have f := Nat.testBit_mod_two_pow 87381 17 j
    rw [decide_eq_false q,Bool.false_and,show (87381:Nat)%2^17=87381 by decide] at f
    exact f.symm
  intro l j q
  have g := congrArg (fun n : Nat => n.testBit j) (show z%2^17=87381 from l)
  dsimp only at g
  rw [Nat.testBit_mod_two_pow,decide_eq_true q,Bool.true_and,stripeBit _ i q] at g
  exact (h j q).trans g

variable {x : Row} {n a b : Nat}

theorem Loaded.reset8 (h : Loaded x n a b) :
    Return (run x b) (head b) (finish (octet (a+b))) := by
  let r := octet (a+b)
  have u := intervals r
  have v (t : Nat) (l : t≤finish r) :
      reset (run (run x b) t) (head b) ↔ stripe17 (view r t) :=
    shortReset (fun j p => h.window t j (by omega))
  exact ⟨fun t l g => quiet.before (clocked r).1 t l
    ((v t (Nat.le_of_lt l)).mp g),(v _ (Nat.le_refl _)).mpr (clocked r).2⟩

theorem Loaded.tagged (h : Loaded x n a b) :
    tag (run x (b+finish (octet (a+b)))) (head b)=octet (a+b) := by
  have u := intervals (octet (a+b))
  rw [run_add,tag,h.window _ _ (by omega),h.window _ _ (by omega),h.window _ _ (by omega)]
  exact tags _

end Rule30.WriteChain.Abacus
