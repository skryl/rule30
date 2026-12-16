import Rule30.QueueDialUnisonDates
import Rule30.QueueDialChorusSource

/-! A local splice below any existing clock. The constructor accepts a command number and an elapsed cost, but no data from that command. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Chorus
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
open Flare.Focus.Path (state live plus)
open Binary (age elapsed)
open Tower.Sentry.Canal hiding first
open Repetition
open Copper.Flag (mark carries)
open Collision (machine root idle q)
set_option maxRecDepth 4096

open Collision (Wire)
structure Line where
  c : Clock
  k : Nat
  elapsed : Nat
  hi : Int
  bound : c.d≤hi
  blank : ∀i>hi,c.x i=false
  period : ∀j,c.P*2^j%13≠0

namespace Line
variable (s : Line)
def ray := s.c.tap (s.k+1)
def tick := s.c.P*s.elapsed
def test := s.c.P*(7*2^s.k-s.c.E)
def guide : Copper.Dart.Ray where
  x := Copper.place s.c.x s.ray
  period := s.c.P*2^(s.k+1)
  flip := by
    have h := Copper.Atlas.shiftFlip (s.c.change (s.k+1)) s.ray
    change Rightmost _ _ (s.ray-s.ray) at h
    rw [Int.sub_self] at h
    exact h
def initial := Collision.calibrated s.guide s.test
def beam := frame s.initial s.tick
def width := s.hi-s.ray

theorem inside : s.ray<s.c.d := by
  apply Int.lt_of_not_ge
  intro h
  exact (s.c.change (s.k+1)).1 (s.c.fixed _ _ h)

theorem over (i : Int) (h : 0<i) :
    s.initial i=s.c.x (s.ray+i) := Collision.upper _ _ i h

theorem clear (i : Int) (h : s.width<i) :
    s.beam i=false := by
  have p := s.inside
  have g := s.bound
  unfold width at h
  have e (j : Int) (l : i≤j) : s.initial j=Copper.place s.c.x s.ray j :=
    s.over j (by omega)
  rw [beam,Ruler.same e _ _ (Int.le_refl _),Copper.Atlas.shiftFrame,tick,←Clock.row,
    s.c.fixed _ _ (by omega),s.blank _ (by omega)]

def wire : Wire where
  x := s.beam
  hi := s.width
  nonneg := by have := s.inside;have := s.bound;unfold width;omega
  clear := s.clear
  time := s.tick
  span := s.tick+1
  pos := by omega
  extra := 0

def shift := s.ray-s.wire.home
def core := Copper.place s.initial (-s.ray)
def template := Unison.blank s.tick 0
def seed := Copper.stitch s.core
  (fun i => s.template.board false (i-s.shift+↑s.tick)) s.ray s.tick
def row := Copper.place s.seed s.shift

theorem kept (i : Int) (l : s.ray≤i) :
    s.seed i=s.initial (i-s.ray) := by
  rw [seed,Copper.upper _ _ _ _ _ l,core,Copper.place,show -s.ray+i=i-s.ray by omega]

theorem equal (i : Int) (l : s.ray<i) : s.seed i=s.c.x i := by
  rw [s.kept i (by omega),s.over _ (by omega),show s.ray+(i-s.ray)=i by omega]

theorem finite : Edge.Finite s.row := by
  refine ⟨s.hi-s.shift,?_⟩
  intro i h
  have u := s.inside
  have z := s.bound
  rw [row,Copper.place,s.equal _ (by omega),s.blank _ (by omega)]

theorem launched {v : Word} {b : Bool} (l : s.c.E≤7*2^s.k)
    (e : s.c.E+s.elapsed=age s.k (b::v)) : s.beam 0=b := by
  have u : 7*2^s.k≤age s.k (b::v) := by
    rw [age,Binary.body,Nat.mul_comm 7]
    exact Nat.mul_le_mul_left _ (by omega)
  have t : s.tick=s.test+s.c.P*(age s.k (b::v)-7*2^s.k) := by
    rw [tick,test,←Nat.mul_add];congr 1;omega
  rw [beam,t]
  exact Collision.readHead _ _ _ _ rfl _ _

theorem surface (i : Int) (l : s.ray≤i) :
    frame s.seed s.tick i=s.beam (i-s.ray) := by
  rw [seed,Ruler.same (Copper.upper _ _ _ _) _ _ l,core,Copper.Atlas.shiftFrame,
    show -s.ray+i=i-s.ray by omega];rfl

theorem assembled {b : Bool} (a : s.beam 0=b) :
    s.row=s.wire.seed b := by
  have m : Unison.Matched s.template s.wire := ⟨rfl,rfl,rfl⟩
  apply Edge.unique s.finite (s.wire.finite b) (t:=s.tick)
  funext j
  let i := s.shift+j-↑s.tick
  have h : i+↑s.tick=s.shift+j := Int.sub_add_cancel _ _
  have t : s.wire.tip=s.ray-s.shift+↑s.tick := by
    have r : s.wire.home=s.wire.tip-↑s.tick := rfl
    unfold shift;omega
  rw [row,Copper.translate]
  by_cases l : i<s.ray
  · have g : j<s.template.tip := by rw [m.joint.1];omega
    have e := m.sameWest false b _ g
    rw [s.template.installed] at e
    change _=run (s.wire.seed b) s.wire.time j
    rw [←e]
    have y := Copper.lower s.core (fun k => s.template.board false (k-s.shift+↑s.tick)) s.ray s.tick i l
    dsimp only at y
    rw [frame,h,show i-s.shift+↑s.tick=j by omega] at y
    exact y
  have z := s.surface i (by omega)
  rw [frame,h] at z
  change _=run (s.wire.seed b) s.wire.time j
  rw [z,s.wire.installed,Wire.board,Copper.place,show -s.wire.tip+j=i-s.ray by omega]
  by_cases k : i=s.ray
  · rw [k,Int.sub_self,a,Wire.line,if_pos rfl]
  exact (s.wire.east b _ (by omega)).symm
end Line

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Chorus
