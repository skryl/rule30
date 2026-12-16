import Rule30.CouplerCellStrike

/-! At the first high, one diagnostic edit suffices to veto the
incoming report on both autonomous rows. -/
namespace Rule30.Coupler.Wicket.Cell
open Rotor.Front.Pair.Compass.Queue.Flare
open QueueVeto.FuseTrack.History (Spot Edge)
open QueueVeto.FuseLine (First live pulse)
open Center.Reverse (word short crop)
open Center (word_bit)
set_option maxRecDepth 8192
set_option maxHeartbeats 420000
set_option Elab.async false
open TrackFront (Reports mark absent)

set_option exponentiation.threshold 140000

variable {x : Row} {a i : Int} {k t : Nat}

def cleared (x : Row) (a : Int) : Row := fun i => if i=a+10 then false else x i

theorem pause (h : Loaded x a) :
    Loaded (cleared x a) a ∧ Sleep (cleared x a) a 1 := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i l
    rw [cleared,if_neg (by omega),h.1 _ l]
  · rw [←h.2]
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases l : j<10
    · rw [word_bit _ _ l,word_bit _ _ l,cleared,if_neg (by omega)]
    have r := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 10≤j)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..) r),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..) r)]
  intro j l
  rw [show j=0 by omega,Nat.mul_zero,run,cleared,if_pos rfl]

theorem cancels (h : Loaded x a) (r : i+14≤a) (l : (2-a+i)%13=1)
    (b : ↑t<2*(a-i)+73) : ¬pulse (cleared x a) i t := by
  obtain ⟨p,s⟩ := pause h
  have g := armed p
  by_cases e : ∃j,Low (cleared x a) a j
  · obtain ⟨j,f⟩ := firstLow e
    have m : 6≤j := Nat.le_of_not_gt fun y => protectedTime p s y f.1
    obtain ⟨u,v,q,_⟩ := timed g r l f
    exact q.2 _ (by omega)
  exact absent l (fun j _ => quiet g (fun m y => e ⟨m,y⟩) j (by omega))

def atHigh (a : Int) (u : Bool) := run (board a (far u)) (22*count u)

theorem causal (u : Bool) (r : i+14≤a) (l : (2-a+i)%13=1) :
    atHigh a u (a+10)=true ∧
    (∃t : Nat,↑t=2*(a-i)+62 ∧ First (atHigh a u) i t ∧ live (run (atHigh a u) t) i) ∧
    ∀t : Nat,↑t<2*(a-i)+73 → ¬pulse (cleared (atHigh a u) a) i t := by
  obtain ⟨s,y⟩ := long (a:=a) u
  have h : Loaded (atHigh a u) a := iterate (load (real u).1) s
  rw [run_add] at y
  have g : Sleep (atHigh a u) a 0 := fun _ b => False.elim (by omega)
  have f := delayed h g y
  refine ⟨f.2,?_,fun _ b => cancels h r l b⟩
  obtain ⟨t,d,e⟩ := timed (armed h) r l f.1
  exact ⟨t,by omega,e⟩

end Rule30.Coupler.Wicket.Cell
