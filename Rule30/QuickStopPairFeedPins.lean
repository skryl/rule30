import Rule30.QuickStopPairFeedTape

/-! Site 38 carries the two incoming bits on their write commands.
At both deliveries the fresh pair appears at sites 30 and 34. The
unread bit and the earlier write have additional raw contacts. -/
namespace Rule30.Quick.Stop.Free.Port.PairFeed

open Tandem (bits wires count)

theorem switches (a b : Bool) :
    (command a b 1 38=a ∧ head (command a b 1)=a ∧ gate (command a b 1)=a) ∧
    (command a b 3 38=b ∧ head (command a b 3)=b ∧ gate (command a b 3)=b) := by
  have l := (Tandem.bound a b).1
  change (wires (command a b 1) 38=a ∧ _) ∧ (wires (command a b 3) 38=b ∧ _)
  rw [snapshot a b (j:=1) (by omega),snapshot a b (j:=3) (by omega)]
  unfold head gate
  rw [Tandem.wires_seed,Tandem.wires_seed]
  cases a <;> cases b <;> decide +kernel

theorem first (a b : Bool) :
    append (command a b 1)=a ∧
    tape (command a b 2)=([false,b,false] ++ if a then Tandem.code else []) := by
  have l := (Tandem.bound a b).1
  have r := (switches a b).1
  rw [append,r.2.1,r.2.2,(measured (a:=a) (b:=b) (j:=2) (by omega)).1]
  cases a <;> cases b <;> decide

theorem second (a b : Bool) :
    append (command a b 3)=b ∧
    tape (command a b 4)=
      ([false] ++ (if a then Tandem.code else []) ++ if b then Tandem.code else []) := by
  have l := (Tandem.bound a b).1
  have r := (switches a b).2
  rw [append,r.2.1,r.2.2,(measured (a:=a) (b:=b) (j:=4) (by omega)).1]
  cases a <;> cases b <;> decide

theorem pins (a b : Bool) :
    (command a b 1 49=b ∧ command a b 2 50=b ∧ command a b 3 49=b) ∧
    (command a b 2 30=(!a) ∧ command a b 2 34=a) ∧
    command a b 3 34=(!a) ∧
    (command a b 4 30=false ∧ command a b 4 34=b ∧ command a b 4 36=a) := by
  have l := (Tandem.bound a b).1
  change (wires (command a b 1) 49=b ∧ wires (command a b 2) 50=b ∧
    wires (command a b 3) 49=b) ∧
    (wires (command a b 2) 30=(!a) ∧ wires (command a b 2) 34=a) ∧
    wires (command a b 3) 34=(!a) ∧
    (wires (command a b 4) 30=false ∧ wires (command a b 4) 34=b ∧
      wires (command a b 4) 36=a)
  rw [snapshot a b (j:=1) (by omega),snapshot a b (j:=2) (by omega),
    snapshot a b (j:=3) (by omega),snapshot a b (j:=4) (by omega),
    Tandem.wires_seed,Tandem.wires_seed,Tandem.wires_seed,Tandem.wires_seed]
  cases a <;> cases b <;> decide +kernel

def inA (late other : Bool) := if late then other else true
def inB (late other : Bool) := if late then true else other
def normal (late other : Bool) := initial (inA late other) (inB late other)
def tick (late : Bool) := if late then 88 else 44
def dropPrefix (late other : Bool) :=
  if late then [false] ++ (if other then Tandem.code else []) else [false,other,false]

theorem delivered (late other : Bool) :
    run (normal late other) (tick late) 30=false ∧
    run (normal late other) (tick late) 34=true ∧
    tape (run (normal late other) (tick late))=dropPrefix late other ++ Tandem.code := by
  cases late
  · exact ⟨(pins true other).2.1.1,(pins true other).2.1.2,(first true other).2⟩
  exact ⟨(pins other true).2.2.2.1,(pins other true).2.2.2.2.1,(second other true).2⟩

end Rule30.Quick.Stop.Free.Port.PairFeed
