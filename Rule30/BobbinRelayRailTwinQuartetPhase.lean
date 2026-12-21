import Rule30.BobbinRelayRailTwinQuartetGate
import Rule30.BobbinRelayRailTwinStageRaceGuardStock

/-!
The clock entering each action has period fifteen. Its outgoing
rotation is exactly the one required to advance time. Pulling a finite
history back through the word therefore only changes a phase in
0 through 14. No other information about earlier commands is needed.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Quartet
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 100000000
set_option maxRecDepth 16000

structure Clocked (bits span time : Nat) (clock : Trace) : Prop where
  positive : 0<span
  steady : Steady pulse clock bits span
  full : past clock time = train pulse [] (time/15) ++ pulse.take (time%15)
  short : ∀r : Fin 16, pulse.take (time%15) ++ clock.take r.val =
    train pulse [] ((time%15+r.val)/15) ++ pulse.take ((time+r.val)%15)

theorem Op.clocked (g : Op) : Clocked g.bits g.span g.time g.clock := by
  cases g <;> constructor <;> first | (apply steady <;> decide +kernel) | decide +kernel

namespace Phase
open Stage.Race.Guard.Stable
variable {w l t i n : Nat} {u v q : Trace} {s : Tape}

theorem both (u v : Trace) (s : Tape) :
    Repeat.unscan (u++v) s=Repeat.unscan v (Repeat.unscan u s) := by
  induction u generalizing s with
  | nil => rfl
  | cons q u ih => rw [List.cons_append,Repeat.unscan,ih,Repeat.unscan]

theorem part (p : Steady pulse q w l) (r : Nat) :
    walk (pulse.take r) w.testBit l=q.take r := by
  have take (t : Trace) (s : Tape) (i : Nat) :
      walk (t.take r) s i=(walk t s i).take r := by
    induction i with
    | zero => rfl
    | succ i ih => rw [walk,ih,Primed.cross_take,walk]
  rw [take,p.1]

theorem unpack (e : walk u w.testBit l=v) (s : Tape) :
    Repeat.unscan u (Rec.concat w.testBit l s)=
    Rec.concat (Repeat.unscan u w.testBit) l (Repeat.unscan v s) := by
  have h : ∀i<l,Rec.concat w.testBit l s i=w.testBit i := fun i hi => if_pos hi
  funext i
  by_cases z : i<l
  · exact (Stage.Zero.Cycle.undo h u i z).trans (if_pos z).symm
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : l≤i)
  change drop (Repeat.unscan u _) l j=_
  rw [after,cover h,e,Rec.tail,Rec.concat,if_neg (by omega),show l+j-l=j by omega]

theorem first (e : Steady pulse q w l) (r : Nat) (h : r≤15) (j : Nat) (k : j<l) :
    Repeat.unscan (pulse.take r) w.testBit j =
      Repeat.unscan (pulse.take (r%15)) w.testBit j := by
  by_cases m : r<15
  · rw [Nat.mod_eq_of_lt m]
  have a : ∀i<l,w.testBit i=fillTrace pulse w.testBit i :=
    fun i hi => (e.2 ⟨i,hi⟩).symm
  have g := Stage.Zero.Cycle.undo a pulse j k
  rw [Repeat.unpacked] at g
  rw [show r=15 by omega]
  exact g

def Prepared (a : Nat → Tape) (n : Nat) :=
  ∀r,r≤15 → ∀i<n,Repeat.unscan (pulse.take r) (a 0) i=a (r%15) i

theorem continueAt {a : Nat → Tape} (h : Prepared a n) (e : Clocked w l t q)
    (r : Nat) (p : r≤15) (hi : i<n) :
    Repeat.unscan (q.take r) (a (t%15)) i=a ((t+r)%15) i := by
  have b : ∀j<n, a (t%15) j=Repeat.unscan (pulse.take (t%15)) (a 0) j := by
    intro j hj
    exact (by simpa using (h (t%15) (by omega) j hj).symm)
  have d : ∀j<n,Repeat.unscan (train pulse [] ((t%15+r)/15)) (a 0) j=a 0 j := by
    intro j hj
    by_cases m : (t%15+r)/15=0
    · rw [m];rfl
    rw [show (t%15+r)/15=1 by omega]
    exact h 15 (by decide) j hj
  rw [Stage.Zero.Cycle.undo b _ i hi,←both,e.short ⟨r,by omega⟩,both,
    Stage.Zero.Cycle.undo d _ i hi]
  simpa using h ((t+r)%15) (by omega) i hi

end Phase
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Quartet
