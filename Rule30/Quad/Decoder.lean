import Rule30.Quad.Collision

/-!
The receiver to the left of the countdown header emits each of
the four standard 22-cell registers on a common schedule. Its low
27 bits can differ in the final beat. Both possibilities impose the
same inverse map on the entire unread strip to their left.
-/
namespace Rule30.Quad
open Packet Plan.Packed Channel
open Preload (Bits Before pre restore rewind)

private def first := 0x10fc710
private def other := 0x36fc710

theorem pre_eq {a b : Nat} (v : Bits) (e : a.testBit 0 = b.testBit 0)
    (f : (a.testBit 0 || a.testBit 1) = (b.testBit 0 || b.testBit 1)) :
    pre a v = pre b v := by
  have aux (i : Nat) :
      restore a v (i+1) = restore b v (i+1) ∧
      restore a v (i+2) = restore b v (i+2) := by
    induction i with
    | zero => exact ⟨e,by simp only [restore,f]⟩
    | succ i ih =>
      refine ⟨ih.2,?_⟩
      change (v (i+1) ^^ (restore a v (i+2) || restore a v (i+1))) =
        (v (i+1) ^^ (restore b v (i+2) || restore b v (i+1)))
      rw [ih.1,ih.2]
  exact funext (fun i => (aux i).2)

private theorem rew (v : Bits) (k : Nat) (hk : k ≤ 12) :
    rewind first k v = rewind other k v := by
  have ok : ∀ i : Fin 12,
      let a := evolve first i.val
      let b := evolve other i.val
      a.testBit 0 = b.testBit 0 ∧
      (a.testBit 0 || a.testBit 1) = (b.testBit 0 || b.testBit 1) := by decide +kernel
  induction k generalizing v with
  | zero => rfl
  | succ k ih =>
    have h := ok ⟨k,by omega⟩
    simp only [rewind]
    rw [ih _ (by omega),pre_eq v h.1 h.2]

def undo : Nat → Bits → Bits
  | 0,v => v
  | k+1,v => rewind first 12 (undo k v)

private def good (target n a z : Nat) : Nat → Bool
  | 0 => decide (22 ≤ n) && agree 22 a target
  | k+1 =>
    let w := shrink n a (groups (z%16))
    decide (27 ≤ n ∧ 0 < w.1) &&
    (agree 27 a first || agree 27 a other) && good target w.1 w.2 (z/16) k

variable {x : Row} {j : Int} {m n a z : Nat} {v : Bits} {q : Q} {c : Option Q}

private theorem passDecoder (k : Nat) (h : Has x j n a) (p : Before x j m (undo k v))
    (ok : good (state q) n a z k = true) :
    Before (run x (12*k)) (j+↑(12*k)) m v ∧
    Register (run x (12*k)) (j+↑(12*k)) q := by
  induction k generalizing x j n a z with
  | zero =>
    simp only [good,Bool.and_eq_true,decide_eq_true_eq] at ok
    simpa [run] using And.intro p (h.replace ok.1 ok.2)
  | succ k ih =>
    simp only [good,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok
    have w := shrink_sound h (groups (z%16)) ok.1.1.2
    rw [duration] at w
    have next : Before (run x 12) (j+↑(12:Nat)) m (undo k v) := by
      rw [undo] at p
      rcases ok.1.2 with b | b
      · exact p.beat (h.replace ok.1.1.1 b) (by decide)
      rw [rew _ 12 (by decide)] at p
      exact p.beat (h.replace ok.1.1.1 b) (by decide)
    rw [show 12*(k+1)=12+12*k by omega,run_add,Int.natCast_add,←Int.add_assoc]
    exact ih w next ok.2


def mix : Q → Q → Q
  | 0, q => q
  | 1, q => if q=1 then 2 else 3
  | 2, 0 => 2
  | 2, 1 => 0
  | 2, 2 => 3
  | 2, 3 => 2
  | 3, q => if q=2 then 0 else 3

/-- Just before the final six beats. Bits 115 and 116 in this word
have been toggled by the two mask bits. -/
def frame : Q → Nat
  | 0 => 0x1d36fc710fc710fc7101c40710fc710fc710
  | 1 => 0xdfc1d490fc710fc7101c40710fc710fc710
  | 2 => 0x2166f9210fc710fc7101c40710fc710fc710
  | 3 => 0x2d0f28710fc710fc7101c40710fc710fc710

def mixed (w s : Q) := frame s ^^^ (w.val <<< 115)

set_option maxRecDepth 12000 in
private theorem decoded : ∀ w s : Q,
    good (state (mix w s)) 142 (mixed w s) 0 6 = true := by decide +kernel

/-- A gate on the four-way packet and two additional independent inputs.
The same unfinished computation to the left works for all sixteen cases. -/
theorem decode {w s : Q} (h : Has x j 142 (mixed w s)) (p : Before x j m (undo 6 v)) :
    Before (run x 72) (j+72) m v ∧ Register (run x 72) (j+72) (mix w s) :=
  passDecoder 6 h p (decoded w s)

end Rule30.Quad
