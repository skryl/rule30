import Rule30.BobbinRelayRailTwinStageRaceOpposedBridgeForward
import Rule30.BobbinRelayRailTwinStageRaceOpposedBridgeRun

/-!
On positive inputs the countdown cell first goes high exactly
thirteen rounds after the original count. A cleared input stays
quiet through round thirteen. The front continues to recur on a
linear schedule independently of these much later observations.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race.Opposed.Bridge
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8000


variable {x : Tape} {n i j r d : Nat} {a b : Bool}

theorem root (h : Live x n i j b) :
    trace x n 2=[if ((j==0) && !b) then hot else cold,hot] := by
  cases j with
  | zero =>
    cases b
    · exact (At.take (a:=[hot,hot]) (b:=Drain.endMark.drop 2) h.rear).1
    exact (At.take (a:=[cold,hot]) (b:=idle.drop 2) h.rear).1
  | succ j =>
    have v := (At.take (a:=pulse) (b:=train pulse (endpoint b) j) h.rear).1
    exact (At.take (a:=[cold,hot]) (b:=pulse.drop 2) v).1

theorem signal (h : Live x (n+1) i j b) :
    scan x n=((j==0) && !b) := by
  have e : state x (n+1)=(if ((j==0) && !b) then hot else cold) :=
    (List.cons.inj (root h)).1
  change (state x (n+1)).bit=_
  rw [e]
  cases ((j==0) && !b) <;> rfl

theorem read (hn : 2≤n) (p : 0<i) (h : Joint (steps x 2) n i j a)
    (u : drop x n=Keep.stock tail) (l : r≤j+13) (e : n+708≤d) :
    let t := 122+Drain.stamp d r
    Rule30.run (shift (row x) n) t (↑t-707-268*↑r)=((r==j+13) && !(j==0)) := by
  obtain ⟨v,w⟩ := initial hn p h u
  have f := (run (by omega) v w l).1
  rw [show n+708+268*r=n+707+268*r+1 by omega] at f
  have q := signal f
  have z : (j+13-r==0)=(r==j+13) := by
    by_cases m : r=j+13
    · subst r;simp
    rw [beq_eq_false_iff_ne.mpr m,beq_eq_false_iff_ne.mpr (show j+13-r≠0 by omega)]
  have t : atTime x (122+Drain.stamp d r) (n+707+268*r)=
      ((r==j+13) && !(j==0)) := by
    rw [run_eq,steps_add,←run_eq,Drain.stamp,observe _ _ _ _ (by omega) (by omega),passes_add]
    rw [z] at q
    exact q
  dsimp only
  rw [shifted,show (↑(122+Drain.stamp d r:Nat)-707-268*↑r-↑n:Int)=
      ↑(122+Drain.stamp d r:Nat)-↑(n+707+268*r) by omega]
  simpa only [atTime,Cascade.frame,Int.zero_add] using t

theorem westPeriod : drop (Keep.stock tail) 708=Repeat.unscan (pulse.take 2) Drain.base := by
  rw [Keep.stock,Keep.port,Guard.pad,Guard.Stable.repeatable stable]
  change drop (Repeat.unscan (pulse.take 2) (Rec.concat Keep.bits.testBit 174 tail)) 708=_
  rw [Guard.Stable.unpack (Guard.Stable.part Keep.locked 2),tail,
    Guard.Stable.unpack (Guard.Stable.part steadyWord 2),show 708=174+534 by rfl,
    Rec.split,Rec.tail,Rec.tail]

theorem periodic : drop (Keep.stock tail) (708+268)=drop (Keep.stock tail) 708 := by
  rw [Rec.split,westPeriod]
  conv => lhs;rw [Drain.copies,Guard.Stable.unpack (Guard.Stable.part Drain.locked 2),Rec.tail]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race.Opposed.Bridge
