import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatTurnQuartRun

/-!
The ordinary write uses only the five adjacent input cells.
The sign is a literal whenever the update is active. During holds
a fixed ten-cell code also displays the dormant direction.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Quart
open Packet (Has evolve)
set_option maxHeartbeats 2600000
set_option maxRecDepth 6200

def read (z : Row) (k : Nat) := Pulse.read (poll z k) (site k)
def write (z : Row) (k : Nat) := Pulse.written (poll z k) (site k)
def mode (z : Row) (k : Nat) := command (poll z k) (site k)
def dir (z : Row) (k : Nat) := heading (poll z k) (site k)
def sign (z : Row) (k : Nat) := poll z k (site k+1)

theorem logic (s : Reg) :
    s.seed.testBit 0=s.hi ∧ s.seed.testBit 2=s.lo ∧
    (s.seed.testBit 3 || s.seed.testBit 4)=s.active ∧
    (s.active=true → s.seed.testBit 1=s.dir) ∧
    (s.seed.testBit 1 ^^ mask s.seed (s.seed.testBit 2))=s.dir ∧
    (evolve s.seed 1).testBit 2=s.next.lo ∧ (evolve s.seed 2).testBit 0=s.next.hi := by
  rcases s with ⟨p,b,d,a⟩
  revert p b d a
  decide +kernel

variable {z : Row} {s : Reg} {j : Int} {k : Nat}

theorem physical (h : Has z j 51 s.seed) :
    z j=s.hi ∧ z (j+2)=s.lo ∧ command z j=s.active ∧
    (s.active=true → z (j+1)=s.dir) ∧ heading z j=s.dir ∧
    Rule30.run z 1 (j+3)=s.next.lo ∧ Rule30.run z 2 (j+2)=s.next.hi := by
  obtain ⟨a,b,c,d,e,f,g⟩ := logic s
  have r := Dial.advance (b:=3) h 1 (by decide) 2 (by decide)
  have t := Dial.advance (b:=1) h 2 (by decide) 0 (by decide)
  have u := h 0 (by decide)
  rw [Int.natCast_zero,Int.add_zero] at u
  rw [Ruler.frame,show j+↑(2:Nat)+↑(1:Nat)=j+3 by omega] at r
  rw [Ruler.frame,show j+↑(0:Nat)+↑(2:Nat)=j+2 by omega] at t
  refine ⟨u.symm.trans a,(h 2 (by decide)).symm.trans b,?_,
    fun l=>(h 1 (by decide)).symm.trans (d l),?_,r.symm.trans f,t.symm.trans g⟩
  · rw [h 3 (by decide),h 4 (by decide)] at c
    exact c
  unfold mask at e
  rw [h 1 (by decide),h 5 (by decide),h 7 (by decide),h 9 (by decide),
      h 3 (by decide),h 6 (by decide),h 2 (by decide)] at e
  exact e

theorem Running.snapshot (h : Running z s) (k : Nat) :
    mode z k=s.script.val.testBit (k%4) ∧ dir z k=(exec s k).dir ∧
    (mode z k=true → sign z k=dir z k) ∧
    read z k=(exec s k).value ∧ write z k=(exec s k).next.value := by
  obtain ⟨a,b,c,d,e,f,g⟩ := physical (h k)
  refine ⟨c.trans (active _ _),e,fun v=>(d (c.symm.trans v)).trans e.symm,?_,?_⟩
  · rw [read,Pulse.read,a,b];rfl
  rw [write,Pulse.written,f,g];rfl

theorem Running.reread (h : Running z s) (k : Nat) :
    let i := site k
    let j := site (k+1)
    Rule30.run (poll z k) 1 (i+3)=poll z (k+1) (j+2) ∧
    Rule30.run (poll z k) 2 (i+2)=poll z (k+1) j ∧
    write z k=read z (k+1) := by
  obtain ⟨_,_,_,_,_,a,b⟩ := physical (h k)
  obtain ⟨c,d,_⟩ := physical (h (k+1))
  exact ⟨a.trans d.symm,b.trans c.symm,
    (h.snapshot k).2.2.2.2.trans (h.snapshot (k+1)).2.2.2.1.symm⟩

theorem Running.program (h : Running z s) (k : Nat) :
    mode z k=s.script.val.testBit (k%4) ∧
    write z k=(read z k+if mode z k then (if sign z k then 1 else 3) else 0)%4 ∧
    read z (k+1)=write z k ∧
    dir z (k+1)=(dir z k ^^ (!mode z k && decide (read z k%2=1))) := by
  obtain ⟨m,d,l,a,b⟩ := h.snapshot k
  have e : mode z k=(exec s k).active := (physical (h k)).2.2.1
  refine ⟨m,?_,(h.reread k).2.2.symm,?_⟩
  · rw [a,b,(arithmetic _).1,←e]
    by_cases c : mode z k=true
    · rw [l c,d]
    rw [if_neg c,if_neg c]
  rw [(h.snapshot (k+1)).2.1,d,e,a,exec]
  exact (arithmetic _).2

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Quart
