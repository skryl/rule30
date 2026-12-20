import Rule30.TrackSpoolQuotientDelaySpreadBoard
import Rule30.TrackSpoolQuotientDelaySelect
import Rule30.HiddenTileRestartGrowth

/-!
An unclocked arrival test. The low byte 0x90 of the pulse is excluded
during the entire idle prefix, including the final five ticks. Only a
moving eight-cell window is needed. This is a contact on every input,
not a stationary detector of halting.
-/
namespace Rule30.TrackSpool.Quotient.Delay.Spread
open LampStop.Octave.Half
open HiddenTile HiddenFollow.Phase Arithmetic
open Ruler (frame)
set_option Elab.async false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5500

def mark (y : Row) (j : Int) := Strip y j 8 0x90
def rhythm := LampStop.Octave.Half.clock

theorem incompatible : ∀r : Fin 68,rhythm r.val=0 →
    (r.val<5 ∨ r.val≥10) ∧
    (rhythm (r.val+1)=0 → rhythm (r.val+2)=3 → rhythm (r.val+5)=3) := by
  decide +kernel

theorem signatures : ∀k : Fin 16,
    let q := 256*k.val+0x90
    eff q=0 ∧ eff (Select.advance q 1)=0 ∧ eff (Select.advance q 2)=3 ∧
      eff (Select.advance q 5)≠3 := by
  decide +kernel

variable {x : Row} {j : Int} {s t : Nat} {d : Bool}

theorem entry (h : LampStop.Octave.Half.Front x j t d) : mark (frame x t) j :=
  h.2.trim (by decide) (by cases d <;> decide)

theorem before (h : LampStop.Octave.Half.Front x j t d)
    (q : t%68=10) (r : s<t) : ¬mark (frame x s) j := by
  intro y
  obtain ⟨k,l,u⟩ := Restart.packed (frame x s) (j+8) 4
  have b : Strip (frame x s) (j+8-↑(8:Nat)) 8 0x90 := by
    rw [show j+8-↑(8:Nat)=j by omega]
    exact y
  have a := HiddenTile.Pace.join b u (by decide)
  rw [show j+8-↑(8:Nat)=j by omega] at a
  have c (i : Nat) (o : i≤5) (p : s+i<t) :
      eff (Select.advance (256*k+0x90) i)=rhythm (s%68+i) := by
    have m := Select.steps a i
    rw [←Ruler.add] at m
    obtain ⟨v,w,g⟩ := h.1 (s+i) p
    have z : v%4=Select.advance (256*k+0x90) i%4 := by
      change v%2^2=Select.advance (2^8*k+0x90) i%2^2
      apply Nat.eq_of_testBit_eq
      intro f
      rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
      by_cases e : f<2
      · rw [←w _ e,←m _ (by omega)]
      simp [e]
    unfold LampStop.Octave.Half.clock at g
    rw [rhythm,LampStop.Octave.Half.clock,
      show (s%68+i)%68=(s+i)%68 by omega,←show eff v=_ from g,eff,eff,z,
      show v%2=Select.advance (256*k+0x90) i%2 by omega]
  obtain ⟨u0,u1,u2,u5⟩ := signatures ⟨k,l⟩
  have g := incompatible ⟨s%68,by omega⟩ ((c 0 (by decide) r).symm.trans u0)
  have z : s%68<5 ∨ s%68≥10 := g.1
  apply u5
  exact (c 5 (by decide) (by omega)).trans
    (g.2 ((c 1 (by decide) (by omega)).symm.trans u1)
      ((c 2 (by decide) (by omega)).symm.trans u2))

theorem first (v : Code) (n : Nat) :
    mark (frame (board v n) (time v n)) 0 ∧
    ∀s<time v n,¬mark (frame (board v n) s) 0 := by
  have h := placed v n
  exact ⟨entry h,fun _ r => before h (by unfold time Pace.Halve.time;omega) r⟩

end Rule30.TrackSpool.Quotient.Delay.Spread
