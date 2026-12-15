import Rule30.TwoFiveWrittenEdit
import Rule30.TwoFiveToffoliArithmetic

/-! Recurrent feedback from two freshly written digits. Both
physical debit borrows are always zero. The two sensor outputs
take their place, with a final inversion to return to site zero. -/
namespace Rule30.Two.Feedback.Five.Written
open Rotor.Front (shift)
open Toffoli.Switch (invert)
open Routing.Op (LeftEq)

structure Loop where
  a : Cmd
  b : Cmd
  room : 8*(a.k+b.k)≤1088+12928*(a.count+b.count)

def tuned (a b ca cb n : Nat) : Loop :=
  let k := Cmd.width a ca
  let l := Cmd.width b cb
  let m := (8*(k+l)-(1088+12928*n)+12927)/12928
  ⟨Cmd.ofNat n a ca,Cmd.ofNat m b cb,by
    change 8*(k+l)≤1088+12928*(n+m)
    omega⟩

namespace Loop

def pad (d : Loop) := 1088+12928*(d.a.count+d.b.count)-8*(d.a.k+d.b.k)
def period (d : Loop) := 13066+142208*(d.a.count+d.b.count)
def tail (d : Loop) := Guarded.block d.b.gate (Toffoli.Switch.tile invert :: Guarded.delay d.pad)
def cycle (d : Loop) := Guarded.block d.a.gate [d.tail]
def input (d : Loop) := Guarded.constant d.cycle
def Ready (d : Loop) := Guarded.Ready d.cycle
def tape (d : Loop) := Guarded.tape (fun _ => d.cycle) 0

theorem ticks (d : Loop) : d.cycle.ticks=d.period := by
  change Guarded.ticks [d.a.gate,d.tail]=_
  rw [Guarded.ticks,Guarded.ticks,Guarded.ticks,Nat.add_zero]
  change d.a.debit.ticks+9+Guarded.ticks
    (d.b.gate :: Toffoli.Switch.tile invert :: Guarded.delay d.pad)=_
  rw [Guarded.ticks,Guarded.ticks,Guarded.delay.ticks]
  change d.a.debit.ticks+9+(d.b.debit.ticks+9+(14+d.pad))=_
  unfold Rearm.Command.ticks Rearm.duration Rearm.opening Cmd.debit pad period
  have := d.room
  dsimp only
  omega

theorem cells (d : Loop) : d.cycle.cells=d.period := by
  change Guarded.cells [d.a.gate,d.tail]=_
  rw [Guarded.cells,Guarded.cells,Guarded.cells,Nat.add_zero]
  change d.a.debit.cells+11+Guarded.cells
    (d.b.gate :: Toffoli.Switch.tile invert :: Guarded.delay d.pad)=_
  rw [Guarded.cells,Guarded.cells,Guarded.delay.cells]
  change d.a.debit.cells+11+(d.b.debit.cells+11+(28+2*d.pad))=_
  unfold Rearm.Command.cells Cmd.debit pad period
  have := d.room
  dsimp only
  omega

theorem tail.act (d : Loop) (q : Bool) : d.tail.act q=(!d.b.pulse q) := by
  change Guarded.compute (d.b.gate :: Toffoli.Switch.tile invert :: Guarded.delay d.pad) q=_
  rw [Guarded.compute,Guarded.compute,Guarded.delay.compute]
  change invert.act (acted d.b.debit q)=_
  rw [d.b.action]
  cases d.b.pulse q <;> rfl

theorem periodic (d : Loop) :
    ∃ a r : Nat, 0<r ∧ a+r≤2^(2*d.period) ∧
      ∀ q j, j< -(d.period:Int)-a → d.input q (j-r)=d.input q j := by
  have h := Guarded.bounded d.cycle
  rwa [Guarded.span,d.cells,d.ticks,Nat.max_eq_right (by omega)] at h

theorem single (d : Loop) (j : Int) :
    d.input false j≠d.input true j ↔ j=0 := Guarded.single _ _

theorem initial (d : Loop) (q : Bool) (i : Nat) :
    d.Ready (run (d.input q) (d.period*i)) :=
  (Guarded.start d.cycle q).live d.ticks d.cells i

def second (d : Loop) (x : Row) (e : Bool) := d.a.issue x e
def done (d : Loop) (x : Row) (e : Bool) := d.tail.exit (d.second x e)
def pivot (d : Loop) := d.a.debit.ticks
def origin (d : Loop) : Int := ↑d.pivot-↑d.a.debit.cells
def intervention (d : Loop) (x : Row) (e : Bool) :=
  if e then Recurrent.toggle (run x d.pivot) (d.origin+3) else run x d.pivot

theorem timings (d : Loop) :
    d.pivot+(9+d.tail.ticks)=d.period ∧
    d.a.debit.cells+(11+d.tail.cells)=d.period := by
  have t := d.ticks
  have w := d.cells
  change d.pivot+9+(d.tail.ticks+0)=d.period at t
  change d.a.debit.cells+11+(d.tail.cells+0)=d.period at w
  omega

theorem returned (d : Loop) (x : Row) :
    d.a.returned x=shift (run x d.pivot) d.origin := by
  funext j
  change run x d.pivot (j+ -(d.a.debit.cells:Int)+↑d.pivot)=_
  rw [shift,origin,show j+ -(d.a.debit.cells:Int)+↑d.pivot=
    j+(↑d.pivot-↑d.a.debit.cells) by omega]

theorem physical (d : Loop) (x : Row) (e : Bool) :
    d.done x e=run (d.intervention x e) (d.period-d.pivot) := by
  have a : edit (d.a.returned x) e=shift (d.intervention x e) d.origin := by
    funext j
    rw [returned]
    cases e <;> simp [edit,intervention,Recurrent.toggle,shift]
    simp only [show (j+d.origin=d.origin+3)=(j=3) by apply propext;omega]
  rw [done,second,Cmd.issue,a,Guarded.Tile.exit,Guarded.after_after,
    Guarded.after,Rotor.Front.move]
  obtain ⟨t,w⟩ := d.timings
  funext j
  rw [shift,shift,Ruler.frame,show 9+d.tail.ticks=d.period-d.pivot by omega]
  congr 1
  unfold origin
  omega

theorem normal (d : Loop) (x : Row) : d.done x false=run x d.period := by
  have := d.timings
  rw [d.physical,intervention,if_neg (by decide),← Rule30.run_add,
    show d.pivot+(d.period-d.pivot)=d.period by omega]

structure Trace (d : Loop) (x : Row) (e : Bool) : Prop where
  first : d.a.Trace x
  signal : d.second x e 0=(decide (d.a.cut<d.a.value x) ^^ e)
  secondWrite : d.b.Trace (d.second x e)
  output : d.done x e 0=(!decide (d.b.cut<d.b.value (d.second x e)))
  next : d.Ready (d.done x e)

variable {d : Loop} {x : Row} {e : Bool}

theorem trace (h : d.Ready x) (e : Bool) : Trace d x e := by
  let p : Guarded.Stream := fun _ => d.cycle
  have a := Guarded.supply p 0
  rw [Guarded.repeated (p:=p) (i:=0) (k:=1) (fun _ _ => rfl)] at a
  have f : LeftEq x (d.a.gate.make (d.tail.make d.tape)) := h.1.trans a
  obtain ⟨v,r,u,g⟩ := Cmd.deliver (u:=d.a) (y:=d.tail.make d.tape) f h.2 e
  have b := d.tail.send (x:=d.second x e) (y:=d.tape) r g
  change Guarded.Valid (d.second x e)
    (d.b.gate :: Toffoli.Switch.tile invert :: Guarded.delay d.pad) ∧
    LeftEq (d.done x e) d.tape ∧ d.done x e 0=d.tail.act (d.second x e 0) ∧
    d.done x e 1=true at b
  rw [Guarded.Valid,tail.act] at b
  obtain ⟨⟨s,_⟩,l,z,k⟩ := b
  have w := Cmd.trace (u:=d.b) (x:=d.second x e) s
  refine ⟨v,u,w,?_,l,k⟩
  rw [z,w.result]
  rfl

theorem all (d : Loop) (q : Bool) (i : Nat) :
    Trace d (run (d.input q) (d.period*i)) false := trace (d.initial q i) false

theorem Trace.logic (h : Trace d x e) :
    d.done x e 0=(!d.b.pulse (d.a.pulse (x 0) ^^ e)) := by
  rw [h.output,h.secondWrite.result,h.signal,h.first.result]
  rfl

theorem Trace.zero (h : Trace d x false) (a : d.a.cut=0) (b : d.b.cut=0) :
    (d.second x false 0=false ↔ d.a.value x=0) ∧
    (run x d.period 0=true ↔ d.b.value (d.second x false)=0) := by
  rw [← d.normal,h.signal,h.output,a,b]
  simp

end Loop
end Rule30.Two.Feedback.Five.Written
