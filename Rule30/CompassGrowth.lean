import Rule30.CompassTallyDepth

/-!
Transfers in both directions, with an increasing total. Each level
uses two launches of one train. Their start times in units of the
tap's period are 3 and 4. At the latter launch the pulse also reaches
the next tap, which starts the next level at time 6 in the old units.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth
open Ruler (frame add)
open HeadContact (Train)

structure Deck where
  tape : Tally.Board
  pad : Nat
  room : pad ≤ tape.cap

structure Point where
  j : Nat
  out : Bool
  age : Nat
  deriving DecidableEq

/-- The tap whose zero flag closes the current leg. The return leg
first tests j itself and then finishes at j+1. -/
def Point.control (p : Point) := if p.out then p.j else p.j+1

namespace Deck
variable (d : Deck)

def period (j : Nat) := d.tape.e.spacing (d.tape.i+j)
def tap (j : Nat) := d.tape.tap j
def cap (j : Nat) := (d.tape.deeper j).cap
def total (j : Nat) := d.cap j-d.pad
def start := d.pad+1
def finish (j : Nat) := d.cap j+1
def entry (j : Nat) (out : Bool) : Point := ⟨j,out,d.start⟩
def last (j : Nat) (out : Bool) : Point :=
  ⟨j,out,d.finish (if out then j else j+1)⟩

def Valid (p : Point) : Prop := d.start≤p.age ∧ p.age≤d.finish p.control

def x (p : Point) := if p.out then d.finish p.j-p.age else p.age-d.start
def y (p : Point) := if p.out then p.age-d.start else d.finish p.j-p.age

def base (j : Nat) (out : Bool) := if out then 3*d.period j else 4*d.period j
def time (p : Point) := d.base p.j p.out + p.age
def row (p : Point) := frame d.tape.e.seed (d.time p)

def change (p : Point) : Point :=
  if p.out then d.entry p.j false else d.entry (p.j+1) true

def next (p : Point) : Point :=
  if p.age=d.finish p.control then d.change p else {p with age := p.age+1}

def cost (p : Point) := d.time (d.next p) - d.time p

theorem double (j : Nat) : d.period (j+1)=2*d.period j := by
  simp only [period,Train.spacing,←Nat.add_assoc,Nat.pow_succ]
  rw [←Nat.mul_assoc,Nat.mul_comm _ 2]

theorem longer (j : Nat) : d.cap j≤d.cap (j+1) := by
  have a := d.tape.e.increasing (show d.tape.i+j<d.tape.i+(j+1) by omega)
  change (d.tape.e.distance (d.tape.i+j)-3)/2≤
    (d.tape.e.distance (d.tape.i+(j+1))-3)/2
  omega

theorem fits (j : Nat) : d.pad≤d.cap j := by
  induction j with
  | zero => exact d.room
  | succ j ih => exact Nat.le_trans ih (d.longer _)

theorem bounds (j : Nat) :
    0<d.start ∧ d.start≤d.finish j ∧ d.finish j<d.period j := by
  have r := d.fits j
  exact ⟨Nat.succ_pos _,Nat.succ_le_succ r,(d.tape.deeper j).limit.2⟩

theorem reach (j : Nat) : j≤2*d.total j + 2*d.pad + 4 := by
  have h : j≤2*d.cap j+4 := (d.tape.height j).2
  unfold total
  omega

theorem first (j : Nat) (o : Bool) : d.Valid (d.entry j o) :=
  ⟨Nat.le_refl _,(d.bounds _).2.1⟩

theorem final (j : Nat) (o : Bool) : d.Valid (d.last j o) :=
  ⟨(d.bounds _).2.1,Nat.le_refl _⟩

theorem fresh {p : Point} (h : d.Valid p) : d.Valid (d.next p) := by
  rw [next]
  split
  · rw [change]
    split <;> exact d.first _ _
  change d.start≤p.age+1 ∧ p.age+1≤d.finish p.control
  unfold Valid at h
  omega

theorem interval {p : Point} (h : d.Valid p) :
    3*d.period p.j≤d.time p ∧ d.time p<6*d.period p.j ∧
      (d.time p<4*d.period p.j ↔ p.out=true) := by
  have a := (d.bounds p.j).2.2
  have b := (d.bounds (p.j+1)).2.2
  rw [d.double] at b
  unfold Valid Point.control at h
  rw [time,base]
  cases e : p.out <;> simp [e] at h ⊢ <;> omega

theorem progress {p : Point} (h : d.Valid p) : d.time p<d.time (d.next p) := by
  rw [next]
  split
  · obtain ⟨_,a,b⟩ := d.interval h
    rw [change]
    split
    · rename_i e
      have := b.mpr e
      change d.time p<4*d.period p.j+d.start
      omega
    change d.time p<3*d.period (p.j+1)+d.start
    rw [d.double]
    omega
  exact Nat.add_lt_add_left (Nat.lt_succ_self _) _

theorem clock {p : Point} (h : d.Valid p) :
    0<d.cost p ∧ d.time p + d.cost p=d.time (d.next p) := by
  have a := d.progress h
  unfold cost
  omega

theorem step {p : Point} (h : d.Valid p) :
    frame (d.row p) (d.cost p)=d.row (d.next p) := by
  rw [row,←add,(d.clock h).2,row]

end Deck
end Rule30.Rotor.Front.Pair.Compass.Growth
