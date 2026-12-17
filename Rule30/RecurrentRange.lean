import Rule30.RecurrentFar

/-!
A forward calculation in the frame which moves six cells west every
thirteen ticks. Only bits certified for every eastern continuation
remain in the prefix. One single step precedes four three-tick steps.
-/
namespace Rule30.Recurrent.Range
open Packet Plan.Packed Routing.Op

structure Block where
  len : Nat
  data : Nat

namespace Block

def holds (z : Block) (x : Row) (j : Int) := Has x j z.len z.data

def one (z : Block) : Block :=
  ⟨if z.data.testBit (z.len-1) then z.len-1 else z.len-2, Plan.Packed.update 1 z.data⟩

def three (z : Block) : Block :=
  let k := loss ((z.data >>> (z.len-6)) &&& 63)
  ⟨if z.len<6 then 0 else z.len-k, evolve (z.data &&& ones z.len) 3⟩

def supply (z : Block) : Block := ⟨19+z.len,tape z.data⟩
def cycle (z : Block) := z.supply.one.three.three.three.three

variable {z : Block} {x : Row} {j : Int}

theorem holds.single (h : z.holds x j) : z.one.holds (step x) (j+1) := by
  intro i hi
  simp only [one] at hi ⊢
  have a : i+1<z.len := by split at hi <;> omega
  have w := update_bit (L:=1) (j:=0) (i:=i) z.data
  simp only [bit,Nat.one_mul,Nat.add_zero] at w
  rw [w,step,show j+1+↑i-1=j+↑i by omega,
    show j+1+↑i=j+↑(i+1) by omega,show j+↑(i+1)+1=j+↑(i+2) by omega,
    ←h _ a,←h _ (show i<z.len by omega)]
  by_cases b : i+2<z.len
  · rw [h _ b]
  have u : z.data.testBit (i+1)=true := by
    rw [show i+1=z.len-1 by omega]
    split at hi <;> first | assumption | omega
  simp [localRule,u]

theorem holds.triple (h : z.holds x j) : z.three.holds (run x 3) (j+3) := by
  by_cases e : z.len<6
  · intro i hi
    simp [three,e] at hi
  unfold holds at h ⊢
  simp only [three,e,if_false]
  apply h.three (by omega)
  have m : loss ((z.data >>> (z.len-6)) &&& 63) ≤ 6 := by
    have q : ∀ i : Fin 64, loss i.val ≤ 6 := by decide +kernel
    exact q ⟨_,Nat.lt_succ_of_le Nat.and_le_right⟩
  omega

def Board (z : Block) (x : Row) := LeftEq x ground ∧ z.holds x 0

theorem Board.next (h : z.Board x) : z.cycle.Board (turn x) := by
  have cmd : Has x (-19) 19 280326 := present.other h.1
  have a : z.supply.holds x (-19) := cmd.append h.2
  have w := a.single.triple.triple.triple.triple
  refine ⟨left h.1,?_⟩
  intro i hi
  have r := w i hi
  change _ = run x 13 ((-19:Int)+1+3+3+3+3+↑i) at r
  rw [show (-19:Int)+1+3+3+3+3+↑i=0+↑i-6 by omega] at r
  exact r

def travel : Nat → Block → Block
  | 0, z => z
  | n+1, z => travel n z.cycle

theorem Board.travelled (h : z.Board x) (n : Nat) : (travel n z).Board (frame x n) := by
  induction n generalizing z x with
  | zero => rwa [frame_zero,travel]
  | succ n ih =>
    rw [travel,Nat.add_comm,frame_add,show frame x 1=turn x by rw [frame_step,frame_zero]]
    exact ih h.next

def fits (z w : Block) := decide (w.len≤z.len) && agree w.len z.data w.data

theorem Board.trim {w : Block} (h : z.Board x) (e : z.fits w=true) : w.Board x := by
  simp only [fits,Bool.and_eq_true,decide_eq_true_eq] at e
  exact ⟨h.1,Has.replace h.2 e.1 e.2⟩

end Block
end Rule30.Recurrent.Range
