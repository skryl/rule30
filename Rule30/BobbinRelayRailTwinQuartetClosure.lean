import Rule30.BobbinRelayRailTwinQuartetPinSlot

/-!
Preparing an arbitrary continuation after a clocked stream.
The next field need not be stable under a pulse. Its preparation
uses only the elapsed time, even after data-dependent slots.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Quartet.Closure
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 4600000
set_option maxRecDepth 4500

def history (t : Nat) := train pulse [] (t/15) ++ pulse.take (t%15)
def prepare (t : Nat) (x : Tape) := Repeat.unscan (history t) x

theorem add (t r : Nat) : history (t+15*r)=train pulse [] r ++ history t := by
  rw [history,history,show (t+15*r)/15=r+t/15 by omega,show (t+15*r)%15=t%15 by omega,
    append_train,List.append_assoc]

theorem more (t : Nat) : history (t+15)=pulse ++ history t := by
  have e := add t 1
  rw [train,train,List.append_nil] at e
  exact e

theorem step (t : Nat) (x : Tape) :
    prepare (t+15) x=prepare t (Repeat.unscan pulse x) := by
  rw [prepare,more,Phase.both]
  rfl

theorem full (r : Nat) (x : Tape) :
    prepare (15*r) x=Repeat.unscan (train pulse [] r) x := by
  rw [prepare,history,show 15*r/15=r by omega,show 15*r%15=0 by omega,
    List.take_zero,List.append_nil]

theorem stock (f : Stream.Program) (r : Nat) :
    prepare r (Stream.deck f 0 0)=Stream.deck f 0 (r%15) := by
  rw [prepare,history,Phase.both,Stage.Race.Guard.Stable.repeatable (Stream.stable f 0),
    Stream.phase _ _ _ (by omega),Nat.mod_mod]

theorem extra (g : Card) (r : Nat) (l : r≤15) :
    history g.time ++ g.clock.take r=history (g.time+r) := by
  have e := g.stable.short ⟨r,by omega⟩
  rw [history,history,show (g.time+r)/15=g.time/15+(g.time%15+r)/15 by omega,
    append_train,List.append_assoc,List.append_assoc,e]

theorem close (g : Card) (l : g.clock.length=15) :
    history g.time ++ g.clock=pulse ++ history g.time := by
  rw [←more,←extra g 15 (by omega),List.take_of_length_le (by omega)]

theorem raw (g : Card) (s : Tape) (t : Nat) :
    prepare t (g.slot s)=Rec.concat (g.raw t) g.span (prepare (t+g.time) s) := by
  induction t using Nat.strongRecOn generalizing s with
  | ind t ih =>
    by_cases h : t<15
    · have d : history t=pulse.take (t%15) := by
        rw [history,Nat.div_eq_of_lt h]
        rfl
      rw [prepare,d,Card.slot,Phase.unpack (Phase.part g.stable.steady _),g.stable.full,
        ←Phase.both,←show history g.time=train pulse [] (g.time/15) ++ pulse.take (g.time%15)
          from rfl,extra _ _ (by omega),Card.raw,Nat.mod_eq_of_lt h,Nat.add_comm g.time t]
      rfl
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 15≤t by omega)
    have len : g.clock.length=15 := by
      have e := g.stable.steady.1
      have a (v : Trace) (y : Tape) (m : Nat) : (walk v y m).length=v.length := by
        induction m with
        | zero => rfl
        | succ m ih =>
          have l (u : Trace) (b : Bool) : (cross u b).length=u.length := by
            induction u generalizing b with
            | nil => rfl
            | cons q u h => rw [cross,List.length_cons,List.length_cons,h]
          rw [walk,l,ih]
      rw [←e,a]
      rfl
    have fixed : Repeat.unscan pulse (g.slot s)=g.slot (Repeat.unscan pulse s) := by
      have z := g.stable.steady
      have m : ∀j<g.span,g.bits.testBit j=fillTrace pulse g.bits.testBit j :=
        fun j l => (z.2 ⟨j,l⟩).symm
      rw [Card.slot,Card.slot,Phase.unpack z.1,g.stable.full,
        ←Phase.both,←show history g.time=train pulse [] (g.time/15) ++ pulse.take (g.time%15)
          from rfl,close g len,Phase.both]
      funext j
      rw [Rec.concat,Rec.concat]
      split
      · have e := Stage.Zero.Cycle.undo m pulse j (by assumption)
        rw [Repeat.unpacked] at e
        exact e
      rfl
    rw [Nat.add_comm 15 k,step,fixed,ih k (by omega),show k+15+g.time=k+g.time+15 by omega,
      step,Card.raw,Card.raw,show (k+15)%15=k%15 by omega]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Quartet.Closure
