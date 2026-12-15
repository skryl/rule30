import Rule30.CompassBellApertureSevenSoundRelayCausal

/-! A short moving source for the literal controller. The same
two commands as the original Sound sender use a common eight-tick
shift of the upper preparation. The generated one is now high. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.RelayGate.Mark
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry
open Canal.Latch (fit fitted)
open SparseTag (Bits)
open Rule30.Pulse.Five (Formula)

def roof (b : Bool) := if b then 0xa111 else 0xa1d8
def ray (n : Nat) := pin 196 n-196
def upper (n : Nat) (b : Bool) : Row := fun i => (roof b).testBit (i-ray n).toNat
def physical (w : Bits) (b : Bool) :=
  fit (upper w.length b) 196 (pin 196 w.length-1) (target 196 w)

variable (w : Bits) (b : Bool)

theorem waiting : Ready (physical w b) 196 w := by
  intro i l
  rw [physical,(fitted _ _ _ _).1]
  change (if i≤pin 196 w.length-1 then target 196 w i else _)=_
  exact if_pos (by omega)

theorem above : Queue.Fast.Top (physical w b) (ray w.length) (roof b) := by
  intro i
  change run (physical w b) 0 _=_
  rw [physical,(fitted _ _ _ _).2 0 (by decide) _ (by unfold ray;omega)]
  rw [run,upper,show (ray w.length+↑i-ray w.length).toNat=i by omega]

structure Stem (n : Nat) (b : Bool) where
  x : Row
  lower : Canal.Lower x 0 0
  top : Queue.Fast.Top x (ray n) (roof b)

def Stem.clock {n : Nat} {b : Bool} (u : Stem n b) : Queue.Fast.Clock where
  x := u.x
  d := ray n+10
  P := 4
  E := Queue.launch 0 [b]
  B j := Canal.witness 0 (ray n+10) (2^(j+2))
  H := Queue.Fast.Top.returns (k:=10) u.top (by cases b <;> decide +kernel)
  L := by
    intro j
    rw [show 4*2^j=2^(j+2) by rw [Nat.pow_add,Nat.mul_comm]]
    exact u.lower.changed _ _

theorem Stem.enabled {n : Nat} {b : Bool} (u : Stem n b) : u.clock.Enabled FirstMark.prog := by
  apply u.clock.calibration (k:=10) u.top rfl
  rw [FirstMark.commands,show u.clock.P=4 from rfl]
  cases b <;> decide +kernel

theorem Stem.tap {n : Nat} {b : Bool} (u : Stem n b) : u.clock.tap 4=ray n := by
  apply u.clock.locate u.top 4
  rw [show u.clock.P=4 from rfl]
  cases b <;> decide +kernel

def mount : Stem w.length b :=
  ⟨physical w b,Shell.start (deliver (waiting w b)),above w b⟩
def clock := (mount w b).clock

theorem enabled : (clock w b).Enabled FirstMark.prog := (mount w b).enabled
theorem tap : (clock w b).tap 4=ray w.length := (mount w b).tap

theorem contact : run (physical w b) 196 (pin 196 w.length)=b := by
  have g := (above w b).run 196 0
  rw [Ruler.frame,Int.natCast_zero,Int.add_zero,ray,show (↑(196:Nat):Int)=196 from rfl,Int.sub_add_cancel] at g
  exact g.trans (by cases b <;> decide +kernel)

theorem generated :
    let c := clock w true
    c.Move 2 (Queue.data FirstMark.prog).length (c.row 0) 49 ∧
    c.Mark 2 1 (c.row 49) ∧ Rightmost (c.row 49) (c.row 33) (ray w.length) ∧
    run (physical w true) 196 (pin 196 w.length)=true := by
  let c := clock w true
  refine ⟨(c.move (enabled w true) (n:=0) (j:=0) (b:=true) (w:=[]) rfl 49).mpr rfl,
    (c.mark (p:=FirstMark.goal) (s:=FirstMark.source [true] 1) (n:=49)
      ⟨3,rfl,rfl⟩).mp FirstMark.made.2,?_,contact w true⟩
  rw [←tap w true]
  exact c.contrast (j:=3) (w:=[]) rfl rfl

theorem observer :
    FirstMark.marked [b] ↔
      ∃ t,(clock w b).Report 2 (Queue.data FirstMark.prog).length 1 t 0 :=
  (clock w b).observer (p:=FirstMark.goal) (enabled w b) rfl

variable {α : Type} (f : Formula α) (v : α → Bool)

theorem received :
    Shell.At (physical (program f v) b) (stage 196 (count f)) 0 (b && f.eval v) := by
  have g := signal (f:=f) (v:=v) (waiting (program f v) b)
  have p := contact (program f v) b
  rw [length] at p
  rwa [p] at g

theorem report :
    let x := physical (program f v) b
    (alarmBit.eventually x ↔ FirstMark.marked [b] ∧ f.eval v=true) ∧
    (Two.alarm.eventually x ↔ FirstMark.marked [b] ∧ f.eval v=true) := by
  rw [Sound.source]
  have p := received b f v
  exact ⟨(Shell.verdict p).1.trans (iff_of_eq (Bool.and_eq_true _ _)),
    (Two.output p).1.trans (iff_of_eq (Bool.and_eq_true _ _))⟩

end Rule30.Watched.Control.Seven.Edge.Sound.RelayGate.Mark
