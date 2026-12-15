import Rule30.TwoSixValveArchiveLoopRun

/-!
Both sides of the transfer are literal cells of the initial Rule 30
evolution in absolute space-time. The ordinary INCX result would
take the nonzero exit. The new receiver is driven by the earlier
high bit and takes the zero exit exactly when that bit is high.
-/
namespace Rule30.Two.Six.Valve.Archive.Loop
open Ray.Field (Board Calibrated)
open Track (Machine Listen Line)
open Dual (offset)

def cell (s : Board) (t i : Nat) := run s.row t (s.tap i+↑t)

def output (s : Board) (v : Slot) :=
  cell s v.now (Log.address (Ray.ROM.length 3) (v.unit.first-(3+2)))

def sender (s : Board) (u : Slot) := cell s u.now (offset u.unit+2)

variable {s : Board} {u v : Slot} {y : Nat}

theorem coordinate (h : Calibrated s) (b t i : Nat) :
    ((s.after b).after t).read i=cell s (b+t) i := by
  rw [Log.after_add,←Pipe.read h];rfl

theorem Report.physical (h : Calibrated s) {c : Ray.State 3} (g : State (v.row s) v.unit c)
    {b : Bool} (e : Report s v b) : output s v=b := by
  obtain ⟨z,l,x⟩ := e
  rw [output,Slot.now,←coordinate h]
  have m := g.choose_spec.1.extent
  unfold offset Log.address at m
  rw [l.raw_eq (v.good h) (by unfold Log.address;omega)] at x
  exact x

theorem prior (h : Calibrated s) (g : Ready s u y) : sender s u=decide (0<y) := by
  rw [sender,Slot.now,←coordinate h]
  exact (State.raw g).2

theorem Round.wire (h : Calibrated s) (r : Head s) (g : Ready s u y) (a : Round s u v) :
    ∃ w k q z,
      Dual.Dispatch (u.row s) table u.unit w ∧
      Route (u.row s) u.unit w k q ∧
      Dual.Dispatch (v.row s) table q v.unit ∧ Listen (v.row s) q.port z ∧
      k=2^(offset w)*(if y=0 then 2 else 1) ∧
      u.now<v.base+q.port.now ∧ v.base+q.port.now<v.now ∧
      cell s (v.base+q.port.now) (offset q)=sender s u ∧
      Dual.branch (v.row s) q z table=(if sender s u then (2,.stay) else (3,.half)) := by
  obtain ⟨w,k,q,d,e,t,l⟩ := a
  have x := (State.next (u.head h r) g d).1
  rw [raise] at x
  have row : v.row s=arrival (u.row s) w k := by rw [Slot.row,l,arrival,Slot.row,Log.after_add]
  have b := State.earlier g d
  obtain ⟨f,c,m⟩ := e.effect (u.good h) g x b
  obtain ⟨z,z0⟩ := f.choose_spec.1.listen
  have e0 := e.read (u.good h) g x b z0
  have t0 := f.later t
  have d0 := State.later g d
  refine ⟨w,k,q,z,d,e,by rw [row];exact t,by rw [row];exact z0,c,
    by unfold Slot.now;omega,by unfold Slot.now;omega,?_,?_⟩
  · rw [←coordinate h,show s.after v.base=arrival (u.row s) w k from row,arrival,
      Log.after_add,m,sender,Slot.now,←coordinate h];rfl
  have z1 : Dual.raw (v.row s) q z true=sender s u := by
    rw [row,e0,sender,Slot.now,←coordinate h];rfl
  have p0 : q.pc=1 := f.pc
  rw [Dual.branch,p0]
  change (if Dual.raw (v.row s) q z true then ((2 : Ray.Label 3),Mode.stay) else (3,.half))=_
  rw [z1]

end Rule30.Two.Six.Valve.Archive.Loop
