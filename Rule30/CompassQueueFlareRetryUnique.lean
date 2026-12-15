import Rule30.CompassQueueFlareRetryEdge
import Rule30.ForwardLoomHistoryPeriod

/-! Uniqueness on whole snapshots for the two-trial family,
including every tick after the first report. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Retry
open Ruler (frame)

theorem slide (n m : Nat) (a b : Bool) (t : Nat) (i : Int) :
    run (board n a b) t i=run (board m a b) t (i+(site m-site n)) := by
  induction t generalizing i with
  | zero =>
    rw [run,run,board,board,Rounds.install,Rounds.install,
      show i+(site m-site n)-site m=i-site n by omega]
    split <;> rename_i l
    · rw [if_pos (by omega)]
    rw [if_neg (by omega)]
  | succ t ih =>
    rw [run,run,Rule30.step,Rule30.step,ih (i-1),ih i,ih (i+1),
      show i-1+(site m-site n)=i+(site m-site n)-1 by omega,
      show i+1+(site m-site n)=i+(site m-site n)+1 by omega]

theorem unique {n m : Nat} {a b c d : Bool} {t u : Nat}
    (h : run (board n a b) t=run (board m c d) u) :
    n=m ∧ a=c ∧ b=d ∧ t=u := by
  have g := Edge.later (Edge.right n a b) t
  have r := Edge.read n a b t g
  rw [h] at r g
  have p := (Edge.read m c d u g).symm.trans r
  have z := g.unique (Edge.later (Edge.right m c d) u)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj p)
  have e (i : Int) : frame (board n c d) t i=frame (board n c d) u i := by
    rw [frame,frame,h,slide n m c d u,show i+↑u+(site m-site n)=i+↑t by omega]
  have q := (clock n c d).sameResidue (k:=t+u) (u:=t) (v:=u) (fun i _ => e i)
  have f := Nat.lt_two_pow_self (n:=t+u)
  rw [Nat.mod_eq_of_lt (show t<2^(t+u) by omega),Nat.mod_eq_of_lt (show u<2^(t+u) by omega)] at q
  unfold site at z
  exact ⟨by omega,rfl,rfl,q⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Retry
