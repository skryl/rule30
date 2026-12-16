import Rule30.DoubleRelayBobbinTrackPostFlashAlarm
import Rule30.FlareRepeatClock

/-! Four literal input taps on an armed Flare. The cyclic tag table
is (1,0), the tape (a,!a,b,!b). Exactly one letter of each pair
causes a write. The first receiver pulse precedes both rereads. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Flash.Data
open Rotor.Front.Pair.Compass.Queue
open Flare
open Fast (Top)
open Rotor.Front.Pair.Compass.Pulse (Word)
set_option Elab.async false
set_option maxRecDepth 4096

def program : CTS.Program where
  size := 2
  positive := by decide
  rules i := [decide (i.val=0)]

def input (a b : Bool) : Word := [a,!a,b,!b]

/-- The two pairs of toggled sites are 35,36 and 32,33. -/
def fuel (a b : Bool) :=
  0x46ea27a8 ^^^ (a.toNat*0xc000000) ^^^ (b.toNat*0x1800000)

def board (a b : Bool) := Rounds.install 0 (fuel a b)
def encoder := Rounds.code 0 (fun w => fuel (w[0]?.getD false) (w[2]?.getD false))

variable (a b : Bool)

theorem installed : encoder.row (input a b)=board a b := Rounds.encoded 0 (fun w => fuel (w[0]?.getD false) (w[2]?.getD false)) (input a b)

theorem size : (encoder.data (input a b)).length=31 := by
  simp only [encoder,Rounds.code,List.length_ofFn]
  change (fuel a b).log2+1=31
  have g : 2^30≤fuel a b ∧ fuel a b<2^31 := by cases a <;> cases b <;> decide
  have n : fuel a b≠0 := by omega
  have := (Nat.le_log2 n).mpr g.1
  have := (Nat.log2_lt n).mpr g.2
  omega

theorem top : Top (board a b) (site 0) (fuel a b) := Rounds.initial 0 _

theorem ready : Armed (board a b) (site 0) :=
  Rounds.armed 0 (by cases a <;> cases b <;> decide)

theorem trigger : first (board a b) 29 :=
  Rounds.alarm (m:=0) (n:=0) (y:=fuel a b) (ready a b) (top a b) (by cases a <;> cases b <;> decide +kernel)

theorem reference :
    begins (board a b) 28 ∧ Column.initialPair (board a b) 27 :=
  ⟨start (ready a b) (trigger a b),(Column.time (ready a b)).mpr (trigger a b)⟩

def clock := Rounds.clock 0 (fuel a b) 0 30 (Binary.age 0 (input a b))
  ((top a b).returns (k:=30) (by cases a <;> cases b <;> decide))

theorem loaded : Binary.Loaded (clock a b) program := by
  change (List.ofFn fun i : Fin (Fast.raw program).length =>
    board a b (site 0+↑(30:Nat)+↑i.val))=Fast.raw program
  cases a <;> cases b <;> decide +kernel

theorem tap1 : (clock a b).tap 1=36 :=
  (clock a b).locate ((top a b).higher 27) 1
    (by rw [show (clock a b).P=1 from rfl]; cases a <;> cases b <;> decide)

theorem tap2 : (clock a b).tap 2=35 :=
  (clock a b).locate ((top a b).higher 26) 2
    (by rw [show (clock a b).P=1 from rfl]; cases a <;> cases b <;> decide)

theorem tap3 : (clock a b).tap 3=33 :=
  (clock a b).locate ((top a b).higher 24) 3
    (by rw [show (clock a b).P=1 from rfl]; cases a <;> cases b <;> decide)

theorem tap4 : (clock a b).tap 4=32 :=
  (clock a b).locate ((top a b).higher 23) 4
    (by rw [show (clock a b).P=1 from rfl]; cases a <;> cases b <;> decide)

theorem literal : let c := clock a b
    [c.x (c.tap 1),c.x (c.tap 2),c.x (c.tap 3),c.x (c.tap 4)]=input a b := by
  dsimp only
  rw [tap1,tap2,tap3,tap4]
  cases a <;> cases b <;> decide +kernel

def tickA := (if a then 155 else 121) + (if b then 72 else 0)
def tickB := tickA a b + (if a then 272 else 48)
def posA := if a then 28 else if b then 26 else 25
def posB := if a then 27 else if b then 25 else 23

theorem geometry :
    28<tickA a b ∧ tickA a b<tickB a b ∧ tickB a b≤499 ∧
    9≤posB a b ∧ posB a b<posA a b := by
  cases a <;> cases b <;> decide

theorem tap5 : (clock a b).tap 5=↑(posA a b) := by
  have h := (clock a b).locate ((top a b).higher (posA a b-9)) 5 (by
    rw [show (clock a b).P=1 from rfl]; cases a <;> cases b <;> decide +kernel)
  rw [h]
  have := geometry a b
  unfold site
  omega

theorem tap6 : (clock a b).tap 6=↑(posB a b) := by
  have h := (clock a b).locate ((top a b).higher (posB a b-9)) 6 (by
    rw [show (clock a b).P=1 from rfl]; cases a <;> cases b <;> decide +kernel)
  rw [h]
  have := geometry a b
  unfold site
  omega

end Rule30.DoubleRelay.Bobbin.Track.Post.Flash.Data
