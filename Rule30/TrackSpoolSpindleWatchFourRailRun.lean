import Rule30.TrackSpoolSpindleWatchFourRail

/-!
Repeatedly swap two operands on the same 334-site carrier. The
aperture advances seven sites west in ordinary coordinates every
nine ticks. All incoming eastern continuations are admitted.
-/
namespace Rule30.TrackSpool.Spindle.Watch.Four.Rail
open Ruler (frame)
open HiddenTile (Strip)
open Quotient.Delay.Select (steps)
set_option maxRecDepth 6500
set_option maxHeartbeats 5500000

variable {x : Row} {j : Int} {q : State}

theorem period (j i : Int) : base j (i+334)=base j i := by
  unfold base line
  rw [show (i+334-j)%334=(i-j)%334 by omega]

theorem epochs (j : Int) (n : Nat) : frame (base j) (9*n)=base (j-↑(16*n:Nat)) := by
  induction n with
  | zero => rw [Nat.mul_zero,Ruler.origin,Int.natCast_zero,Int.sub_zero]
  | succ n ih =>
    rw [show 9*(n+1)=9*n+9 by omega,Ruler.add,ih,again,
      show j-↑(16*n:Nat)-16=j-↑(16*(n+1):Nat) by omega]

theorem wave (j : Int) (n : Nat) :
    frame (base j) n=fun i => line (n%9) (i-(j-↑(16*(n/9):Nat))) := by
  have a := move (j-↑(16*(n/9):Nat)) (n%9) (by omega)
  rw [←epochs,←Ruler.add,show 9*(n/9)+n%9=n by omega] at a
  exact a

theorem Active.stock (h : Active x j q) : Strip x (j-16) 16 plate.code := by
  intro i l
  rw [h.2 _ (by omega)]
  unfold base line
  rw [show ((j-16+↑i-j)%334).toNat=318+i by omega]
  exact facts.2.2.1 ⟨i,l⟩

theorem Active.east (h : Active x j q) : ∀i,i<j+2 → x i=base j i := by
  intro i r
  by_cases a : i<j
  · exact h.2 _ a
  let k := (i-j).toNat
  have l : k<2 := by unfold k;omega
  rw [show i=j+↑k by unfold k;omega,h.1.clear k (by omega)]
  unfold base line
  rw [show ((j+↑k-j)%334).toNat=k by omega]
  exact (facts.2.2.2.1 ⟨k,l⟩).symm

theorem Active.next (h : Active x j q) :
    Active (frame x 9) (j-16) (square q) := by
  obtain ⟨u,a⟩ := Burst.room h.1 (readout q).1 2
  have v := HiddenTile.Pace.join h.stock a plate.bound
  refine ⟨(steps v 9).trim (Nat.le_refl _) (facts.1 q u),?_⟩
  intro i r
  rw [←again]
  apply light_cone
  intro m _ l
  exact h.east m (by omega)

theorem Active.turn (h : Active x j q) :
    Active (frame x 18) (j-32) q := by
  have a := h.next.next
  rwa [←Ruler.add,show j-16-16=j-32 by omega,facts.2.1] at a

theorem Active.forever (h : Active x j q) (n : Nat) :
    Active (frame x (18*n)) (j-↑(32*n:Nat)) q := by
  induction n with
  | zero => rw [Nat.mul_zero,Ruler.origin,Int.natCast_zero,Int.sub_zero];exact h
  | succ n ih =>
    rw [show 18*(n+1)=18*n+18 by omega,Ruler.add,
      show j-↑(32*(n+1):Nat)=j-↑(32*n:Nat)-32 by omega]
    exact ih.turn

end Rule30.TrackSpool.Spindle.Watch.Four.Rail
