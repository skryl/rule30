import Rule30.QueueDialCollisionSource

/-! The two readings coexist. Reserve consecutive ranks for the
earlier pair and a calibrated head for the later copy. The only
payload placed at the later socket is the evolved physical bit. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Collision
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
open Flare.Focus.Path (state live plus)
open Binary (age elapsed)
open Tower.Sentry.Canal hiding first
open Repetition
set_option maxRecDepth 4096
open Copper.Atlas (depth bank shiftFlip digit prior rank rate shiftFrame translated)
open Copper.Dart (Ray distance)

def q : Copper.GuardFork.Socket := ⟨machine,5,0,0⟩
def period := q.period
def ray := q.ray

theorem positive : 0<period := q.clock.positive

theorem below : ray<0 := by
  apply Int.lt_of_not_ge
  intro h
  exact (q.clock.change (q.command+1)).1 (q.clock.fixed _ _ h)

def sample : Ray where
  x := Copper.place q.base ray
  period := period*2^6
  flip := by
    have h := shiftFlip (q.clock.change (q.command+1)) ray
    change Rightmost _ _ (ray-ray) at h
    rw [Int.sub_self] at h
    exact h

variable (n : Nat) (b : Bool)
def record := b::b::List.replicate (late n-7) false
def stage := bank sample (record n b)
def width := Copper.Atlas.depth sample (record n b)
def height : Int := ↑(width n b)-ray
def price := age 5 (now b 5).tape
def strobe := Binary.elapsed machine (input b)
def tick (k : Nat) := period*strobe b k
def early := tick b 5
def read := tick b (late n)
def gap := period*(strobe b (late n)-strobe b 5)
def test := period*(7*2^late n-price b)
def bankRow := calibrated (stage n b) (test n b)
def upperRow := frame (bankRow n b) (gap n b)
def payload := upperRow n b 0

theorem speed : (stage n b).period=period*2^(late n+1) := by
  have a : 6+(record n b).length=late n+1 := by
    have := large n
    simp [record];omega
  rw [stage,rate]
  change period*2^6*_=_
  rw [Nat.mul_assoc,←Nat.pow_add,a]

theorem elevated : 0<height n b := by unfold height;have := below;omega

theorem top (i : Int) (l : height n b≤i) :
    bankRow n b i=q.base (i-height n b) := by
  have z := elevated n b
  rw [bankRow,upper _ _ _ (by omega)]
  unfold height width at *
  rw [stage,Copper.Atlas.prior _ _ _ (by have := below;omega)]
  change q.base (ray+(i-↑(Copper.Atlas.depth sample (record n b))))=_
  apply congrArg q.base
  omega

theorem clear (i : Int) (l : height n b≤i) :
    upperRow n b i=q.base (i-height n b) := by
  have u (j : Int) (m : height n b≤j) :
      bankRow n b j=Copper.place q.base (-height n b) j := by
    rw [top n b _ m,Copper.place,show -height n b+j=j-height n b by omega]
  rw [upperRow,Ruler.same u _ _ l,Copper.Atlas.shiftFrame,show -height n b+i=i-height n b by omega]
  exact q.clock.fixed _ _ (show 0≤i-height n b by omega)

def reference := {q.clock with E:=age 0 (input b)}

theorem ageAt (k : Nat) :
    age 0 (input b)+strobe b k=age k (now b k).tape :=
  (Binary.reaches (c:=reference b) rfl (infinite b k)).2.1

theorem far : price b≤7*2^late n := by
  have r : price b≤1024 := by cases b <;> decide +kernel
  have t := Nat.pow_le_pow_right (by decide : 0<2) (large n)
  omega

theorem timeOrder :
    early b+gap n b=read n b ∧ gap n b=
      test n b+period*(age (late n) (b::tail n b)-7*2^late n) := by
  have a : age 0 (input b)+strobe b 5=price b := ageAt b 5
  have h := ageAt b (late n)
  rw [bodyAt] at h
  have f := far n b
  have r : 7*2^late n≤age (late n) (b::tail n b) := by
    rw [Binary.age,Binary.body]
    rw [Nat.mul_comm 7]
    exact Nat.mul_le_mul_left _ (by omega)
  constructor
  · rw [early,read,tick,tick,gap,←Nat.mul_add,Nat.add_sub_of_le (by omega)]
  rw [gap,test,←Nat.mul_add]
  congr 1;omega

theorem emitted : payload n b=b := by
  rw [payload,upperRow,(timeOrder n b).2]
  exact readHead _ _ _ _ (speed n b) _ _

variable (u : Nat)
def wire : Wire where
  x := upperRow n b
  hi := height n b+↑q.width
  clear i l := by
    rw [clear n b _ (by omega)]
    exact q.north _ (by omega)
  nonneg := by have := elevated n b;omega
  time := read n b
  span := read n b+1
  pos := by omega
  extra := u

def seed := (wire n b u).seed (payload n b)
def anchor := (wire n b u).home
def header := anchor n b u+height n b

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Collision
