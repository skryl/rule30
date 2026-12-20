import Rule30.BobbinRelayRailTwinStageRaceOpposedBridgeFront

/-!
A linear-time observation on the very same orbit as the inverse
countdown. Every 180 ordinary ticks the entire selected count
returns, with its low marker and the same literal downstream word.
This observation remains valid indefinitely in both branches.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race.Opposed.Bridge
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8000


variable {x : Tape} {n i j r : Nat} {a : Bool}

theorem present (hn : 2≤n) (p : 0<i) (h : Joint (steps x 2) n i j a)
    (d : drop x n=Keep.stock tail) :
    Primed (steps x 482) (n+708) pulse (15*Keep.result i j) (Turn.lead false) ∧
    drop (steps x 482) (n+708)=Drain.base := by
  obtain ⟨u,t⟩ := Keep.both hn p h d
  obtain ⟨w,f⟩ := Stage.unpack t
  have v := advance (by omega) u.forward w
  rw [show (482:Nat)=122+15*24 by decide,steps_add]
  apply Guard.continueAt (w:=bits) (l:=534) (r:=24) (by decide) _ v
  rw [Guard.pad,Guard.Stable.repeatable Drain.stable]
  exact t

theorem refresh (hn : 2≤n)
    (h : Primed x n pulse (15*i) (Turn.lead false))
    (d : drop x n=Drain.base) (r : Nat) :
    Primed (steps x (180*r)) (n+268*r) pulse (15*i) (Turn.lead false) ∧
    drop (steps x (180*r)) (n+268*r)=Drain.base := by
  induction r with
  | zero => exact ⟨h,d⟩
  | succ r ih =>
    obtain ⟨v,f⟩ := ih
    have w := (Stage.unpack (f.trans Drain.copies)).1
    have z := Drain.throughFront (by omega) v w
    rw [Nat.mul_succ,Nat.mul_succ,steps_add,←Nat.add_assoc]
    exact Guard.continueAt (w:=Drain.bits) (l:=268) (r:=12) (by decide)
      (f.trans Drain.loadBase.symm) z

theorem persistent (hn : 2≤n) (p : 0<i) (h : Joint (steps x 2) n i j a)
    (d : drop x n=Keep.stock tail) (r : Nat) :
    Primed (steps x (482+180*r)) (n+708+268*r) pulse (15*Keep.result i j) (Turn.lead false) ∧
    drop (steps x (482+180*r)) (n+708+268*r)=Drain.base := by
  obtain ⟨v,f⟩ := present hn p h d
  rw [steps_add]
  exact refresh (by omega) v f r

theorem echo (hn : 2≤n) (p : 0<i) (h : Joint (steps x 2) n i j a)
    (d : drop x n=Keep.stock tail) (r : Nat) :
    Rule30.run (shift (row x) n) (482+180*r) (-225-88*↑r)=(j != 0) := by
  have v := AndWave.exactFront (persistent hn p h d r).1
  rw [show n+708+268*r=n+707+268*r+1 by omega] at v
  have e := forward_sample v (Nat.zero_le _)
  have q : (0 != Keep.result i j)=(j != 0) := by
    by_cases u : j=0
    · subst j;rfl
    rw [Keep.result,if_neg u,bne_iff_ne.mpr (show 0≠i by omega),bne_iff_ne.mpr u]
  rw [q,run_eq,←steps_add,Nat.add_zero,←run_eq] at e
  rw [shifted,show (-225-88*↑r-↑n:Int)=↑(482+180*r:Nat)-↑(n+707+268*r) by omega]
  simpa only [atTime,Cascade.frame,Int.zero_add] using e

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race.Opposed.Bridge
