import Rule30.TwoFiveVelocityTile
import Rule30.TwoFiveGuardedDelay
import Rule30.TwoFiveGuardedReturn
import Rule30.TwoFiveRearm

/-!
One recurrent phase at the same physical site. A low subtraction
sets the Compass growth rate. Its zero flag starts a high subtraction
and the final borrow returns to the origin. The operands come from a
fixed tape, while the starting bit is live.
-/
namespace Rule30.Two.Feedback.Five.Stationary

structure Loop where
  a : Rearm.Command
  b : Rearm.Command
  m : Nat
  pos : 0<m
  room : 8*(a.k+b.k)+120*m≤1044+12928*(a.count+b.count)

def Loop.pad (d : Loop) :=
  1044+12928*(d.a.count+d.b.count)-(8*(d.a.k+d.b.k)+120*d.m)
def Loop.period (d : Loop) := 13072+142208*(d.a.count+d.b.count)+700*d.m
def Loop.mid (d : Loop) := Velocity.tile d.m d.pos
def Loop.tile (d : Loop) :=
  Guarded.block d.a.tile (d.mid :: d.b.tile :: Guarded.delay d.pad)
def Loop.input (d : Loop) := Guarded.constant d.tile
def Loop.Ready (d : Loop) := Guarded.Ready d.tile

/-- Every pair of magnitudes and every positive growth limit fit,
by extending the second countdown if the drift requires it. -/
def tuned (a b n m : Nat) : Loop :=
  let k := Joint.width a
  let j := Joint.width b
  let w := m+1
  let r := (8*(k+j)+120*w-(1044+12928*n)+12927)/12928
  ⟨⟨n,k,a,Joint.width_ok _⟩,⟨r,j,b,Joint.width_ok _⟩,w,by omega,by
    change 8*(k+j)+120*w≤1044+12928*(n+r)
    omega⟩

theorem Loop.ticks (d : Loop) : d.tile.ticks=d.period := by
  change Guarded.ticks (d.a.tile :: d.mid :: d.b.tile :: Guarded.delay d.pad)=_
  rw [Guarded.ticks,Guarded.ticks,Guarded.ticks,Guarded.delay.ticks]
  change d.a.ticks+(82+820*d.m+(d.b.ticks+d.pad))=d.period
  unfold Rearm.Command.ticks Rearm.duration Rearm.opening pad period
  have := d.room
  omega

theorem Loop.cells (d : Loop) : d.tile.cells=d.period := by
  change Guarded.cells (d.a.tile :: d.mid :: d.b.tile :: Guarded.delay d.pad)=_
  rw [Guarded.cells,Guarded.cells,Guarded.cells,Guarded.delay.cells]
  change d.a.cells+(144+940*d.m+(d.b.cells+2*d.pad))=d.period
  unfold Rearm.Command.cells pad period
  have := d.room
  omega

theorem Loop.action (d : Loop) (q : Bool) :
    d.tile.act q=(!q && decide (d.a.a=0) && decide (d.b.a=0)) := by
  change Guarded.compute (d.a.tile :: d.mid :: d.b.tile :: Guarded.delay d.pad) q=_
  rw [Guarded.compute,Guarded.compute,Guarded.compute,Guarded.delay.compute]
  change d.b.apply (!(d.a.apply q))=_
  simp [Rearm.Command.apply]

theorem Loop.periodic (d : Loop) :
    ∃ a r : Nat, 0<r ∧ a+r≤2^(2*d.period) ∧
      ∀ q j, j< -(d.period:Int)-a → d.input q (j-r)=d.input q j := by
  have h := Guarded.bounded d.tile
  rwa [Guarded.span,d.cells,d.ticks,Nat.max_eq_right (by omega)] at h

theorem Loop.single (d : Loop) (j : Int) :
    d.input false j≠d.input true j ↔ j=0 := Guarded.single _ _

theorem Loop.blank (d : Loop) (q : Bool) (j : Int) (hj : 1<j) : d.input q j=false := by
  rw [input,Guarded.constant,Guarded.seed,if_neg (by omega),if_neg (by omega),
    decide_eq_false (by omega)]

theorem Loop.ready (d : Loop) (q : Bool) (i : Nat) :
    d.Ready (run (d.input q) (d.period*i)) :=
  (Guarded.start d.tile q).live d.ticks d.cells i

theorem Loop.edit {d : Loop} {x : Row} (h : d.Ready x) (i : Nat) :
    d.Ready (run (Recurrent.toggle x 0) (d.period*i)) :=
  (Guarded.Ready.edit h).live d.ticks d.cells i

end Rule30.Two.Feedback.Five.Stationary
