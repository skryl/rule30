import Rule30.TrackSpoolSpindleReelCause
import Rule30.Forward
import Rule30.HiddenTileRestartInverse

/-!
A moving-frame interface for the four-cell Forward register.
The west side of a packet sees the same effective two temporal
columns before release, independent of the data in the register.
-/
namespace Rule30.TrackSpool.Spindle.Thread
open Packet (Has evolve loss)
open Plan.Packed (join ones)
open Ruler (frame)
open HiddenTile (Strip)
open Rule30.Forward (packet Op)
set_option maxRecDepth 7200
set_option maxHeartbeats 3000000

def tone (t : Nat) := (0xee0fbb >>> (2*(t%12)))%4
def eff (q : Nat) := q%4 ||| (2*(q%2))
def Border (x : Row) (j : Int) (t : Nat) := ∃q : Fin 4, Strip x j 2 q.val ∧ eff q.val=tone t
def Before (x : Row) (j : Int) (p t : Nat) :=
  ∀i,i<t → Border (frame x i) j (p+i)
def Register (x : Row) (j : Int) (b : Bool) := Has x j 4 (Forward.state b)
def Slot (x : Row) (j : Int) (c : Op) := Has x j 456 (packet c)

def valid (p n q : Nat) : Nat → Bool
  | 0 => true
  | k+1 =>
    decide (6≤n) && (eff q == tone p) && (eff (evolve q 1) == tone (p+1)) &&
    (eff (evolve q 2) == tone (p+2)) &&
    valid (p+3) (n-loss ((q >>> (n-6)) &&& 63)) (evolve (q &&& ones n) 3) k

variable {x : Row} {j : Int} {n p q k t r : Nat}

theorem read (h : Has x j n q) (l : 2+2*t≤n) (e : eff (evolve q t)=tone p) :
    Border (frame x t) j p := by
  have a := h.after t l
  refine ⟨⟨evolve q t%4,Nat.mod_lt _ (by decide)⟩,?_,?_⟩
  · intro i u
    dsimp only
    rw [show 4=2^2 by rfl,Nat.testBit_mod_two_pow,decide_eq_true u,Bool.true_and,
      frame,show j+↑i+↑t=j+↑t+↑i by omega]
    exact (a i u).symm
  dsimp only
  rw [eff,Nat.mod_mod,Nat.mod_mod_of_dvd _ (by decide : 2∣4)]
  exact e

theorem sound (h : Has x j n q) (e : valid p n q k=true) :
    Before x j p (3*k) := by
  induction k generalizing x p n q with
  | zero => intro i l;omega
  | succ k ih =>
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at e
    obtain ⟨⟨⟨⟨a,b⟩,c⟩,d⟩,z⟩ := e
    intro i l
    match i with
    | 0 => exact read h (by omega) b
    | 1 => exact read h (by omega) c
    | 2 => exact read h (by omega) d
    | i+3 =>
      have g : loss ((q >>> (n-6)) &&& 63)≤6 := by
        exact (by decide : ∀j : Fin 64,loss j.val≤6)
          ⟨_,Nat.lt_succ_of_le Nat.and_le_right⟩
      have f : Has (frame x 3) j (n-loss ((q >>> (n-6)) &&& 63))
          (evolve (q &&& ones n) 3) := by
        intro r u
        rw [frame,show j+↑r+↑(3:Nat)=j+↑3+↑r by omega]
        exact h.three a (by omega) _ u
      have w := ih f z i (by omega)
      rwa [←Ruler.add,show 3+i=i+3 by omega,show p+3+i=p+(i+3) by omega] at w

end Rule30.TrackSpool.Spindle.Thread
