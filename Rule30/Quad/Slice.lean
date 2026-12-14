import Rule30.Channel

/-!
A twelve-tick packet certificate using groups of one and three ticks.
When the rightmost known bit is one, only that bit needs to be discarded
by a single tick. The other bits have known inputs or a forced OR.
-/
namespace Rule30.Quad
open Packet Plan.Packed Channel

private def cut (n a : Nat) : Nat := if a.testBit (n-1) then n-1 else n-2

variable {x : Row} {j : Int} {n a : Nat}

private theorem single (h : Has x j n a) (enough : 2 ≤ n) :
    Has (run x 1) (j+1) (cut n a) (evolve a 1) := by
  have early := h.after (m:=n-2) 1 (by omega)
  intro i hi
  by_cases lo : i < n-2
  · exact early i lo
  rw [cut] at hi
  have one : a.testBit (n-1) = true := by split at hi <;> first | assumption | omega
  have eq : i+1=n-1 := by split at hi <;> omega
  have middle := (h (n-1) (by omega)).symm.trans one
  have u := update_bit (L:=1) (i:=i) (j:=0) a
  simp only [Plan.Packed.bit,Nat.one_mul,Nat.add_zero,eq,one,Bool.true_or,h i (by omega)] at u
  rw [evolve,evolve,u,run,run,step,
    show j+1+(i:Int)=j+↑(n-1) by omega,
    show j+↑(n-1)-1=j+i by omega,middle]
  simp [localRule]

def elapsed : List Bool → Nat
  | [] => 0
  | b::bs => (if b then 3 else 1) + elapsed bs

def shrink (n a : Nat) : List Bool → Nat × Nat
  | [] => (n,a)
  | false::bs =>
    if 2 ≤ n then shrink (cut n a) (evolve a 1) bs else (0,0)
  | true::bs =>
    if 6 ≤ n then shrink (n-loss ((a >>> (n-6)) &&& 63)) (evolve (a &&& ones n) 3) bs
    else (0,0)

theorem shrink_sound (h : Has x j n a) (bs : List Bool) (ok : 0 < (shrink n a bs).1) :
    Has (run x (elapsed bs)) (j+↑(elapsed bs)) (shrink n a bs).1 (shrink n a bs).2 := by
  induction bs generalizing x j n a with
  | nil => simpa [shrink,elapsed,run]
  | cons b bs ih =>
    cases b
    · simp only [shrink] at ok ⊢
      split at ok
      · rename_i enough
        rw [if_pos enough,elapsed,run_add,Int.natCast_add,←Int.add_assoc]
        exact ih (single h enough) ok
      omega
    simp only [shrink] at ok ⊢
    split at ok
    · rename_i enough
      have bound : loss ((a >>> (n-6)) &&& 63) ≤ 6 := by
        have q : ∀ i : Fin 64, loss i.val ≤ 6 := by decide +kernel
        exact q ⟨_,Nat.lt_succ_of_le Nat.and_le_right⟩
      rw [if_pos enough,elapsed,run_add,Int.natCast_add,←Int.add_assoc]
      exact ih (h.three enough (by omega)) ok
    omega

/-- One hexadecimal digit describes how each twelve-tick interval
is grouped. All eleven schedules have length twelve in physical time. -/
def groups : Nat → List Bool
  | 1 => [false,false,true,false,true,true]
  | 2 => [false,false,true,true,false,true]
  | 3 => [false,false,true,true,true,false]
  | 4 => [false,true,false,false,true,true]
  | 5 => [false,true,false,true,true,false]
  | 6 => [false,true,true,false,false,true]
  | 7 => [false,true,true,true,false,false]
  | 8 => [true,false,false,true,true,false]
  | 9 => [true,false,true,true,false,false]
  | 10 => [true,true,false,false,true,false]
  | _ => [true,true,true,true]

theorem duration (i : Nat) : elapsed (groups i) = 12 := by
  unfold groups
  split <;> rfl

/-- Check the 24 unread cells closest to the packet at every twelve
ticks. The target consists of the same 24 cells and the new state. -/
def check (s target n a mask : Nat) : Nat → Bool
  | 0 => decide (24+22 ≤ n) && agree (24+22) a (join 1 24 s target)
  | k+1 =>
    let z := shrink n a (groups (mask%16))
    decide (24 ≤ z.1) && agree 24 z.2 s && check s target z.1 z.2 (mask/16) k

theorem checked {s target mask t : Nat} {u : List Token} (h : Tape x j u)
    (last : Has x (j-24) 24 s) (input : Has x (j-24) n a)
    (ok : check s target n a mask t = true) :
    Tape (run x (12*t)) (j+↑(12*t)) u ∧
    Has (run x (12*t)) (j+↑(12*t)) 22 target ∧
    ∀ k ≤ t, ∀ i, j-↑(span u)-24 ≤ i → i < j → run x (12*k) (i+↑(12*k)) = x i := by
  induction t generalizing x j n a mask with
  | zero =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    have reg := (Has.split (n:=24) (m:=22) (input.replace ok.1 ok.2)).2
    refine ⟨by simpa [run] using h,by simpa [run] using reg,?_⟩
    intro k hk i _ _
    simp [show k=0 by omega,run]
  | succ t ih =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    have mid := shrink_sound input (groups (mask%16)) (by have := ok.1.1;omega)
    rw [duration,show j-24+↑(12:Nat)=j+12-24 by omega] at mid
    have same := mid.replace ok.1.1 ok.1.2
    have moved : ∀ i, j-↑(span u)-24 ≤ i → i < j → run x 12 (i+12) = x i := by
      intro i lo hi
      by_cases far : i < j-24
      · exact h.safe.2 i lo far
      have eq := (same (i-(j-24)).toNat (by omega)).symm.trans (last _ (by omega))
      rwa [show j+12-24+↑(i-(j-24)).toNat=i+12 by omega,
        show j-24+↑(i-(j-24)).toNat=i by omega] at eq
    have z := ih (h.shift moved) same mid ok.2
    rw [Nat.mul_succ,show 12*t+12=12+12*t by omega,run_add,Int.natCast_add,
      ←Int.add_assoc]
    refine ⟨z.1,z.2.1,?_⟩
    intro k hk i lo hi
    cases k with
    | zero => simp [run]
    | succ k =>
      have a := z.2.2 k (by omega) (i+12) (by omega) (by omega)
      rw [show 12*(k+1) = 12+12*k by omega,run_add,Int.natCast_add,←Int.add_assoc]
      exact a.trans (moved i lo hi)

end Rule30.Quad
