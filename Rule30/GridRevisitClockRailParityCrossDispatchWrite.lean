import Rule30.GridRevisitClockRailParityCrossDispatchRun

/-!
The generated zero contact on one unedited orbit selects how much to load
before the following instruction. The trial theorem isolates that one cell
and reads the effect at the next physical command, even when that next
command is an attempted decrement at zero.
-/
namespace Rule30.Grid.Revisit.ClockRail.Parity.Cross.Register
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Race Growth
open Shadow.Control
open Counter (Window)
open Guard.Stable (segment)
set_option maxHeartbeats 4400000
set_option maxRecDepth 7000
set_option Elab.async false
open Opposed (Joint)

namespace Dispatch

variable {f : Program} {j k a b : Nat}

theorem reload (v : Legal f j k) (op : f k=.reload a b) :
    let t := clock f j k
    let u := Rule30.run (row (start f j)) t (site f j k)
    let n := Select.result a b u
    Joint (passes (start f j) (spent f (k+1))) (port f j (k+1)) (Select.head a b) n false ∧
    drop (passes (start f j) (spent f (k+1))) (port f j (k+1))=load f (k+1) ∧
    Rule30.run (row (start f j)) (clock f j (k+1)) (site f j (k+1))=(n != 0) := by
  have v' : Legal f j (k+1) := by
    intro r l
    by_cases e : r=k
    · rw [e,op];exact True.intro
    exact v r (by omega)
  have h := loop v'
  rw [frontAt,stateAt,op,Instr.top,Instr.act,
    show Select.head a b-1+1=Select.head a b by unfold Select.head Select.trim;omega] at h
  have p := probe v'
  rw [stateAt,op,Instr.act] at p
  have z : Select.result a b (stateAt f j k != 0)=(if stateAt f j k=0 then b+a else b) := by
    by_cases m : stateAt f j k=0
    · rw [m];rfl
    rw [bne_iff_ne.mpr m,if_neg m];rfl
  dsimp only
  rw [probe v,z]
  exact ⟨h.1,h.2,p⟩

def override (f : Program) (j k : Nat) (w : Bool) :=
  replace (passes (start f j) (offset f k)) (location f j k) w

theorem force (v : Legal f j k) (op : f k=.reload a b) (w : Bool) :
    let y := passes (override f j k w) (Select.cost a b-1)
    Joint y (port f j (k+1)) (Select.head a b) (Select.result a b w) false ∧
    drop y (port f j (k+1))=load f (k+1) := by
  obtain ⟨h,d⟩ := loop v
  rw [first,op] at d
  rw [override,offset,location,port_next,op,passes_add]
  exact Select.write h d w

theorem causal (v : Legal f j k) (op : f k=.reload a b) (w : Bool) :
    Rule30.run (Rec.trial (row (start f j)) (clock f j k) (site f j k) w)
      (clock f j (k+1)-clock f j k) (site f j (k+1))=(Select.result a b w != 0) := by
  obtain ⟨h,d⟩ := force v op w
  have z : Select.head a b=Select.head a b-1+1 := by unfold Select.head Select.trim;omega
  rw [z] at h
  have g := Instr.raw (port_large f j (k+1)) h (d.trans (first f _))
  have m := space f j k
  have r : offset f (k+1)=offset f k+(Select.cost a b-1+(f (k+1)).sense) := by
    rw [offset,offset,spent_next,op,Instr.sense,Instr.cost]
    have := Select.bounds a b;omega
  have q := (Flip.Reset.transfer (start f j) w (p:=location f j k)
    (d:=offset f k) (e:=Select.cost a b-1+(f (k+1)).sense) (by omega)
    m.2.2.2.2 m.2.2.2.1).2
  rw [passes_add _ (Select.cost a b-1),←r] at q
  exact q.trans g

theorem invert (v : Legal f j k) (op : f k=.reload a 0) (p : 0<a) (w : Bool) :
    Rule30.run (Rec.trial (row (start f j)) (clock f j k) (site f j k) w)
      (clock f j (k+1)-clock f j k) (site f j (k+1))=(!w) := by
  rw [causal v op]
  cases w <;> simp [Select.result,Signal.choose,Nat.ne_of_gt p]

end Dispatch

end Rule30.Grid.Revisit.ClockRail.Parity.Cross.Register
