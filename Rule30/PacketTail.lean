import Rule30.PacketFactor

/-!
The last four digits before the marker are determined by the new
register alone. A single 13-bit check, six ticks before the register
returns, certifies both possibilities for all continuations.
-/
namespace Rule30.Diagonal.Packets
open Packet Plan.Packed Stride
open Forward (Op Ready act packet state)
open GrowingWord (one two three)

def trail (y : Bool) (i : Nat) : Digit :=
  if y then (if i=3 then zero else three)
  else if i=0 then two else if i=1 then zero else if i=2 then one else three

structure Shape (u : Tape) (n : Nat) (x : Bool) : Prop where
  long : 4 ≤ n
  tail : ∀ i < 4, u (n-4+i) = trail x i

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private def code (y : Bool) := if y then 0x720 else 0xc20

private theorem clock : elapsed (List.replicate 102 true) = 306 := by decide +kernel

private theorem returnCode (c : Op) (x : Bool) :
    checkSteps (code (act c x)) 13 460 (join 1 456 (packet c) (state x))
      (List.replicate 102 true) = true := by decide +revert +kernel

private theorem lastBits (y : Bool) (j : Fin 4) :
    ((evolve (code y) (2+j.val)).testBit (7-2*j.val),
     (evolve (code y) (2+j.val)).testBit (8-2*j.val)) = trail y j.val := by
  decide +revert +kernel

theorem baseline (c : Op) (j : Fin 4) :
    letter c (224+j.val) = if j.val=0 then two else trail true j.val := by
  decide +revert +kernel

private theorem before {r : Row} {a : Int} {x : Bool} {w : Stream} (h : Ready r a x w) :
    Has (run r 306) (a-150) 13 (code (act (w 0) x)) := by
  have v : Has r (a-456) 456 (packet (w 0)) := h.tape 0
  have m := v.append (m:=4) (b:=state x)
    (by rw [show a-456+↑(456:Nat)=a by omega]; exact h.reg)
  have e := sound m (returnCode (w 0) x)
  rwa [clock,show a-456+↑(306:Nat)=a-150 by omega] at e

private theorem readEnd {r : Row} {a : Int} {y : Bool} (h : Has r a 13 (code y))
    (i : Nat) (lt : i<4) : readAt r (a+12) (2+i) = trail y i := by
  have m := h.after (m:=13-2*(2+i)) (2+i) (by omega)
  have g := m (7-2*i) (by omega)
  have j := m (8-2*i) (by omega)
  have e := lastBits y ⟨i,lt⟩
  dsimp only at e
  rw [readAt,← e,g,j]
  congr 2 <;> omega

variable {u : Tape} {n : Nat} {x : Bool} {w : Stream}

theorem Frame.shape (h : Frame u n x w) :
    Shape (powers u 84) (n+228) (act (w 0) x) := by
  refine ⟨by omega,?_⟩
  intro i hi
  have e := Sweep.orbit (realized_blank u) 0 84
  rw [Nat.zero_add,realize_all] at e
  rw [← e,show n+228-4+i=n+222+(2+i) by omega,tailAt,
      show 84+(n+222)=n+306 by omega,run_add,
      show (↑(84:Nat):Int)-↑(n+222:Nat) = -↑n-150+12 by omega]
  exact readEnd (before h.physical) i hi

theorem shape (x : Bool) (w : Stream) {k : Nat} (pos : 0 < k) :
    Shape (powers (input x w) (84*k)) (cut k) (track w x k) := by
  cases k with
  | zero => omega
  | succ k =>
    rw [Nat.mul_succ,Sweep.powers_add,show cut (k+1)=cut k+228 by unfold cut;omega,track]
    have e := (factor x w k).shape
    rwa [show shift w k 0 = w k by simp [shift]] at e

end Rule30.Diagonal.Packets
