import Rule30.TwoFiveToffoliSwitch
import Rule30.TwoFiveVelocityBorrow

/-! Two independent switches and two arbitrary-width arithmetic
operations recur with an input at the same physical site. The
borrow from each subtraction controls the next switch. -/
namespace Rule30.Two.Feedback.Five.Toffoli.Switch
open Routing.Op (LeftEq)
open Guarded (after)

structure Loop where
  first : Cmd
  a : Rearm.Command
  second : Cmd
  b : Rearm.Command
  room : 8*(a.k+b.k)≤1078+12928*(a.count+b.count)

def tuned (s r : Cmd) (a b n : Nat) : Loop :=
  let k := Joint.width a
  let j := Joint.width b
  let m := (8*(k+j)-(1078+12928*n)+12927)/12928
  ⟨s,⟨n,k,a,Joint.width_ok _⟩,r,⟨m,j,b,Joint.width_ok _⟩,by
    change 8*(k+j)≤1078+12928*(n+m)
    omega⟩

namespace Loop

def pad (d : Loop) := 1078+12928*(d.a.count+d.b.count)-8*(d.a.k+d.b.k)
def period (d : Loop) := 13052+142208*(d.a.count+d.b.count)
def rest (d : Loop) := d.a.tile :: tile d.second :: d.b.tile :: Guarded.delay d.pad
def cycle (d : Loop) (s : Cmd) := Guarded.block (tile s) d.rest
def input (d : Loop) := Guarded.constant (d.cycle d.first)
def Ready (d : Loop) := Guarded.Ready (d.cycle d.first)
def tape (d : Loop) := Guarded.tape (fun _ => d.cycle d.first) 0
def following (d : Loop) := Guarded.compile d.rest d.tape
def launch (d : Loop) (s : Cmd) (x : Row) :=
  LeftEq x (make s d.following) ∧ x 1=true

def low (x : Row) := after x 14 28
def middle (d : Loop) (x : Row) := d.a.tile.exit (low x)
def high (d : Loop) (x : Row) := low (d.middle x)
def result (d : Loop) (s : Cmd) (q : Bool) :=
  d.b.apply (d.second.act (d.a.apply (s.act q)))

theorem ticks (d : Loop) (s : Cmd) : (d.cycle s).ticks=d.period := by
  change Guarded.ticks (tile s :: d.a.tile :: tile d.second :: d.b.tile :: Guarded.delay d.pad)=_
  rw [Guarded.ticks,Guarded.ticks,Guarded.ticks,Guarded.ticks,Guarded.delay.ticks]
  change 14+(d.a.ticks+(14+(d.b.ticks+d.pad)))=d.period
  unfold Rearm.Command.ticks Rearm.duration Rearm.opening pad period
  have := d.room
  omega

theorem cells (d : Loop) (s : Cmd) : (d.cycle s).cells=d.period := by
  change Guarded.cells (tile s :: d.a.tile :: tile d.second :: d.b.tile :: Guarded.delay d.pad)=_
  rw [Guarded.cells,Guarded.cells,Guarded.cells,Guarded.cells,Guarded.delay.cells]
  change 28+(d.a.cells+(28+(d.b.cells+2*d.pad)))=d.period
  unfold Rearm.Command.cells pad period
  have := d.room
  omega

theorem action (d : Loop) (s : Cmd) (q : Bool) : (d.cycle s).act q=d.result s q := by
  change Guarded.compute (tile s :: d.a.tile :: tile d.second :: d.b.tile :: Guarded.delay d.pad) q=_
  rw [Guarded.compute,Guarded.compute,Guarded.compute,Guarded.compute,Guarded.delay.compute]
  rfl

theorem periodic (d : Loop) :
    ∃ a r : Nat, 0<r ∧ a+r≤2^(2*d.period) ∧
      ∀ q j, j< -(d.period:Int)-a → d.input q (j-r)=d.input q j := by
  have h := Guarded.bounded (d.cycle d.first)
  rwa [Guarded.span,d.cells,d.ticks,Nat.max_eq_right (by omega)] at h

theorem single (d : Loop) (j : Int) :
    d.input false j≠d.input true j ↔ j=0 := Guarded.single _ _

theorem initial (d : Loop) (q : Bool) (i : Nat) :
    d.Ready (run (d.input q) (d.period*i)) :=
  (Guarded.start (d.cycle d.first) q).live (d.ticks _) (d.cells _) i

structure Trace (d : Loop) (s : Cmd) (x : Row) : Prop where
  head : Armed x s
  gate : low x 0=s.act (x 0)
  aStep : Rearm.Step (Rearm.align (low x) d.a) d.a
  aBit : d.middle x 0=d.a.apply (low x 0)
  body : Armed (d.middle x) d.second
  gate' : d.high x 0=d.second.act (d.middle x 0)
  bStep : Rearm.Step (Rearm.align (d.high x) d.b) d.b
  bBit : run x d.period 0=d.b.apply (d.high x 0)
  final : run x d.period 0=d.b.tile.exit (d.high x) 0
  next : d.Ready (run x d.period)

variable {d : Loop} {s : Cmd} {x : Row}

theorem Trace.answer (h : Trace d s x) : run x d.period 0=d.result s (x 0) := by
  rw [h.bBit,h.gate',h.aBit,h.gate]
  rfl

theorem Trace.write (h : Trace d s x) :
    Stationary.value d.a (low x)+(!(low x 0)).toNat=
      d.a.a+Stationary.base d.a*(d.middle x 0).toNat ∧
    Stationary.value d.b (d.high x)+(!(d.high x 0)).toNat=
      d.b.a+Stationary.base d.b*(run x d.period 0).toNat := by
  rw [h.final]
  exact ⟨Stationary.write h.aStep,Stationary.write h.bStep⟩

theorem trace (h : d.launch s x) : Trace d s x := by
  have e := (d.cycle s).send (y:=d.tape) (x:=x) h.1 h.2
  change (d.cycle s).Observed x ∧ LeftEq ((d.cycle s).exit x) d.tape ∧
    (d.cycle s).exit x 0=_ ∧ (d.cycle s).exit x 1=true at e
  rw [Guarded.still x _ (d.ticks s) (d.cells s),d.action] at e
  obtain ⟨v,k,out,g⟩ := e
  change Guarded.Valid x (tile s :: d.a.tile :: tile d.second :: d.b.tile :: Guarded.delay d.pad) at v
  rw [Guarded.Valid,Guarded.Valid,Guarded.Valid,Guarded.Valid] at v
  obtain ⟨a,b,_,c,f,_,u,r,_,l,m,_⟩ := v
  have y : run x d.period 0=d.b.apply (d.high x 0) := by
    change _=d.b.apply ((tile d.second).exit (d.a.tile.exit ((tile s).exit x)) 0)
    rw [r,f,b]
    exact out
  refine ⟨a,b,c,f,u,r,l,y,?_,k,g⟩
  exact y.trans m.symm

theorem Ready.prepare (h : d.Ready x) : d.launch d.first x := by
  let p : Guarded.Stream := fun _ => d.cycle d.first
  have k := Guarded.supply p 0
  rw [Guarded.repeated (p:=p) (i:=0) (k:=1) (fun _ _ => rfl)] at k
  exact ⟨h.1.trans k,h.2⟩

theorem all (d : Loop) (q : Bool) (i : Nat) :
    Trace d d.first (run (d.input q) (d.period*i)) := trace (d.initial q i).prepare

/-- Change any subset of the four command sites on this return. -/
def patch (d : Loop) (x : Row) (s : Cmd) : Row :=
  fun j => if j<0 then make s d.following j else x j

theorem Ready.changed (h : d.Ready x) (s : Cmd) (j : Int) :
    patch d x s j≠x j ↔ (j= -12 ∧ s.a≠d.first.a) ∨
    (j= -3 ∧ s.b≠d.first.b) ∨ (j= -2 ∧ s.c≠d.first.c) ∨ (j= -1 ∧ s.d≠d.first.d) := by
  rw [patch]
  split
  · rw [h.prepare.1 j (by assumption),Switch.edit]
  simp [show j≠ -12 by omega,show j≠ -3 by omega,show j≠ -2 by omega,show j≠ -1 by omega]

theorem Ready.edited (h : d.Ready x) (s : Cmd) : Trace d s (patch d x s) :=
  trace ⟨fun _ hi => if_pos hi,h.2⟩

theorem Ready.later (h : d.Ready x) (s : Cmd) (i : Nat) :
    Trace d d.first (run (patch d x s) (d.period*(i+1))) := by
  rw [Nat.mul_succ,Nat.add_comm,Rule30.run_add]
  exact trace (Ready.prepare ((h.edited s).next.live (d.ticks _) (d.cells _) i))

end Loop
end Rule30.Two.Feedback.Five.Toffoli.Switch

namespace Rule30.Two.Feedback.Five.Toffoli.Switch
open Rearm (loop)

def invert : Cmd := ⟨true,false,false,false⟩

def alternating (n k l : Nat) (room : 8*(k+l)≤1078+12928*n) : Loop :=
  ⟨normal,loop n k,invert,loop 0 l,by simpa [loop] using room⟩

/-- Editing the target of the first switch for one cycle reverses
the bit at every later return, even after the command is restored. -/
theorem reversed {n k l : Nat} {room : 8*(k+l)≤1078+12928*n} {x : Row}
    (h : (alternating n k l room).Ready x) (i : Nat) :
    let d := alternating n k l room
    let y := d.patch x invert
    (∀ j, y j≠x j ↔ j= -12) ∧
      run y (d.period*(i+1)) 0=(!run x (d.period*(i+1)) 0) := by
  let d := alternating n k l room
  have same (q : Bool) : d.result d.first q=(!q) := by
    cases q <;> rfl
  have change (q : Bool) : d.result invert q=q := by cases q <;> rfl
  refine ⟨?_,?_⟩
  · intro j
    simp only [h.changed]
    simp [alternating,invert,normal]
  have a : d.Ready x := h
  change run (d.patch x invert) (d.period*(i+1)) 0=(!run x (d.period*(i+1)) 0)
  induction i with
  | zero =>
    rw [Nat.zero_add,Nat.mul_one,(a.edited invert).answer,(Loop.trace a.prepare).answer,
      same,change,Bool.not_not]
    rfl
  | succ i ih =>
    have u : d.Ready (run x (d.period*(i+1))) :=
      Guarded.Ready.live a (d.ticks _) (d.cells _) _
    rw [Nat.mul_succ d.period (i+1),Rule30.run_add,Rule30.run_add x,
      (a.later invert i).answer,(Loop.trace u.prepare).answer,same,same,ih]

end Rule30.Two.Feedback.Five.Toffoli.Switch
