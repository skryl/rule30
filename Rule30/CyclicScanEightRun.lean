import Rule30.CyclicScanEightCode

/-! Every logical generation is an actual binary source sweep. At any positive boundary the emitted queue and its current rule phase are specified in full. Exhaustion agrees in both directions, including all-zero final queues. -/
namespace Rule30.CyclicScan.Coupled
open HiddenTile.Ivy.Fifo (Word line)
open DoubleRelay.Bobbin
open Code (shift emit pass epoch)
set_option Elab.async false

def Holds (m : Machine) (c : CTS.Config (program m)) (b : Bool) (s : State) :=
  ∃p u,c=actual m b p u ∧ scan p u=s

variable {m : Machine} {c : CTS.Config (program m)} {b : Bool} {s : State}

theorem holds (m : Machine) (b : Bool) (s : State) :
    Holds m (start m b s) b s := ⟨false,pack s,rfl,loaded _⟩

theorem Holds.advance (g : Holds m c b s) :
    pass c=actual m (!b) s.1 (relay (m b) s.2) ∧
      Holds m (pass c) (!b) (step (m b) s) := by
  obtain ⟨p,u,rfl,rfl⟩ := g
  exact ⟨generated _ _ _ _,_,_,generated _ _ _ _,issued _ _ _⟩

theorem first (m : Machine) (b : Bool) (s : State) :
    pass (start m b s)=actual m (!b) s.1 (relay (m b) s.2) := (holds _ _ _).advance.1

def side (b : Bool) : Nat → Bool
  | 0 => b
  | n+1 => side (!b) n

theorem shifted {p : CTS.Program} (c : CTS.Config p) (n : Nat) :
    epoch c (n+1)=epoch (pass c) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [epoch,ih,epoch]

theorem Holds.run (g : Holds m c b s) (n : Nat) :
    Holds m (epoch c n) (side b n) (evolve m b s n) := by
  induction n generalizing c b s with
  | zero => exact g
  | succ n ih =>
    rw [shifted,evolve,side]
    exact ih g.advance.2

def date (m : Machine) (b : Bool) (s : State) (n : Nat) :=
  Code.elapsed (start m b s) n

theorem exact (m : Machine) (b : Bool) (s : State) (n : Nat) :
    Holds m (iterateSource CTS.next (start m b s) (date m b s n))
      (side b n) (evolve m b s n) := by
  rw [date,Code.source]
  exact (holds _ _ _).run _

theorem full (m : Machine) (b : Bool) (s : State) (n : Nat) :
    let v := evolve m b s n
    let d := side b n
    iterateSource CTS.next (start m b s) (date m b s (n+1))=
      actual m (!d) v.1 (relay (m d) v.2) := by
  dsimp only
  rw [date,Code.source,epoch]
  exact ((holds _ _ _).run _).advance.1

theorem raw (m : Machine) (b : Bool) (s : State) (n : Nat) :
    let v := evolve m b s n
    let d := side b n
    line (program m) (input b s) (date m b s (n+1))=
      tape (!d) (relay (m d) v.2) :=
  congrArg CTS.Config.tape (full m b s n)

theorem Holds.empty (g : Holds m c b s) (h : c.tape=[]) : s.2=[] := by
  obtain ⟨p,u,rfl,rfl⟩ := g
  change tape b u=[] at h
  rw [(noBlank _ _).mp h]
  rfl

theorem Holds.depleted (g : Holds m c b s) (h : s.2=[]) : (pass c).tape=[] := by
  rw [g.advance.1,h]
  rfl

def drains (m : Machine) (b : Bool) (s : State) :=
  ∃n,(evolve m b s n).2=[]

theorem stops (m : Machine) (b : Bool) (s : State) :
    Halts CTS.next CTS.halted (start m b s) ↔ drains m b s := by
  rw [Code.boundary]
  constructor
  · rintro ⟨n,h⟩
    exact ⟨n,((holds _ _ _).run n).empty h⟩
  rintro ⟨n,h⟩
  exact ⟨n+1,((holds _ _ _).run n).depleted h⟩

end Rule30.CyclicScan.Coupled
