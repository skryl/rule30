import Rule30.BobbinLogicTailMirrorCarrySelectPair

/-! For a single two-way call the binary controller has a bound linear
in its two prospective output words, independent of either population.
The populations themselves cost five bits per unit at installation. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror.Carry.Select
open HiddenTile.Ivy.Fifo (line)
open Action (rep)
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

theorem packets (a : Bool) (v : Tape) :
    (v.flatMap (packet a)).length≤39*v.length := by
  induction v with
  | nil => simp
  | cons d v ih =>
    have l := (show ∀a d,(packet a d).length≤39 by decide) a d
    rw [List.flatMap_cons,List.length_append,List.length_cons]
    omega

theorem replicateCost (w : Tape) (m : Nat) : (rep w m).length=w.length*m := by
  induction m with
  | zero => simp [rep]
  | succ m ih => rw [rep,List.length_append,ih,Nat.mul_succ,Nat.add_comm]

theorem tuningCost (p q : Digit) : (tune p q).length≤236 := by
  rw [tune,List.length_append,replicateCost,replicateCost,
      show (kick false).length=30 by rfl,show (kick true).length=29 by rfl]
  omega

def volume (f : Bool → State) := (f false).ones.length+(f true).ones.length

theorem codeCost (f : Bool → State) : (states f).length≤294+39*volume f := by
  simp only [states,body,List.length_append,volume]
  have l := packets false (f false).ones
  have r := packets true (f true).ones
  have t := tuningCost (f false).write (f true).write
  rw [show front.length=30 by rfl,show rear.length=28 by rfl]
  omega

theorem preimage (v : Tape) : (Latch.writeState 4 ⟨4,v⟩).length=6*v.length := by
  rw [Latch.writeState]
  change (v.flatMap (Latch.writeDigit 4)++[]).length=_
  rw [List.append_nil]
  induction v with
  | nil => rfl
  | cons d v ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,
      (show ∀d,(Latch.writeDigit 4 d).length=6 by decide) d,ih]
    omega

theorem bounded (f : Bool → State) : (script f).length≤9300+1170*volume f := by
  have v := Drift.size (Gate.stem .zero) [4,1,4,4] (launch f) rfl
  change (script f).length≤480+5*(launch f).length at v
  rw [launch,preimage] at v
  have c := codeCost f
  omega

def install (s : Registers) (f : Bool → Registers) (v : Bool → Tape) :=
  Energy.literal 0 (s.data (script (actions f v)))

theorem exactSize (s : Registers) (c : Tape) :
    (s.data c).length=s.west+1+c.length+s.east := by
  have h : (marker s.bit).length=1 := by cases s.bit <;> rfl
  rw [Registers.data,List.length_append,List.length_append,List.length_append,h,
    twos,replicateCost,ones,List.length_replicate,List.length_singleton,Nat.one_mul]

theorem storage (s : Registers) (f : Bool → Registers) (v : Bool → Tape) :
    (install s f v).length≤5*(s.west+1+s.east+9300+1170*volume (actions f v)) := by
  rw [install,Energy.size,exactSize,show (0:Digit).val=0 by rfl]
  have t := bounded (actions f v)
  omega

theorem binaryData (s : Registers) (f : Bool → Registers) (v : Bool → Tape) :
    let w := install s f v
    read w (stamp w 9)=⟨0,(next s f).data (v s.bit)⟩ := by
  dsimp only
  rw [Fifo.exact,install,Energy.install,updateBoth]

theorem binaryHalt (s : Registers) (f : Bool → Registers) (v : Bool → Tape) :
    (∃i,line source (install s f v) i=[]) ↔ drains ⟨0,(next s f).data (v s.bit)⟩ := by
  rw [Fifo.halt,install,Energy.install,Depth.drop _ 9,updateBoth]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror.Carry.Select
