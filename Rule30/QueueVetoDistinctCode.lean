import Rule30.QueueVetoDistinctTaps

/-! Five varying sites in each initial row. Each depends on only one
input. The other sites, including the receiver, are the same on all jobs. -/
namespace Rule30.QueueVeto.Distinct
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Fast (Top)
open HiddenTile.Ivy.Fifo (Word line)
open Penta
open Penta.Needle (Counts Loaded Stamp View Key)
open Penta.Match.Tide (Lane)
open Both (program word initial tape answer rankBit touch)
open Pin.Passage (Verdict)
open Tidepool (Pool)
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

def date := 11723
def origin := Tidepool.start date+12
def literal (a b : Bool) := 719+(data a b <<< 12)
def feed (a b : Bool) : Row := fun i => (literal a b).testBit i.toNat
def row (a b : Bool) := Tidepool.install date (feed a b)
def view (a b : Bool) := viewOf (row a b) origin

def A := 544
def C := 736
def B := 1950

theorem opening : Tidepool.Opens date := by unfold Tidepool.Opens;decide

theorem measurements :
    origin=375417 ∧ Pin.place date=375403 ∧ ↑A+shift date=375941 ∧
    ↑C+shift date=376133 ∧ ↑B+shift date=377347 ∧ Pin.due date=762526 :=
  by decide +kernel

variable (a b : Bool)

theorem start : Top (row a b) origin (data a b) := by
  intro i
  rw [origin,Int.add_assoc,row,Tidepool.literal _ _ _ (by omega),feed,
    show ((12:Int)+↑i).toNat=12+i by omega,
    ←Nat.testBit_shiftRight,show literal a b >>> 12=data a b by cases a <;> cases b <;> decide]

theorem shared (c d : Bool) (i : Int) (h : i<origin) : row a b i=row c d i := by
  by_cases l : i<Tidepool.start date
  · exact Tidepool.common _ _ _ _ l
  rw [row,row,Tidepool.install,Tidepool.install,if_neg l,if_neg l,feed,feed]
  have g : (i-Tidepool.start date).toNat<12 := by unfold origin at h;omega
  exact (by decide +kernel : ∀a b c d,∀j : Fin 12,(literal a b).testBit j.val=(literal c d).testBit j.val)
    a b c d ⟨_,g⟩

theorem layout : Base (row a b) 13 51 ∧ ∀k≥(375430:Int),row a b k=false := by
  constructor
  · have h := Pin.cover (Tidepool.input (feed a b)) date 6
    rw [←Tidepool.constructed _ opening] at h
    exact (Pin.ready date).exterior h (Nat.zero_le _)
  intro k h
  have l := measurements.1
  have s := start a b (k-origin).toNat
  rw [Int.toNat_of_nonneg (by omega),show origin+(k-origin)=k by omega] at s
  rw [s,Nat.testBit_lt_two_pow]
  exact Nat.lt_of_lt_of_le (show data a b<2^13 by cases a <;> cases b <;> decide)
    (Nat.pow_le_pow_right (by decide) (by omega))

def left (i : Int) := i=origin+7 ∨ i=origin+10 ∨ i=origin+11
def right (i : Int) := i=origin+2 ∨ i=origin+8

theorem separation (i : Int) :
    (row a b i≠row (!a) b i ↔ left i) ∧ (row a b i≠row a (!b) i ↔ right i) := by
  by_cases h : i<origin
  · rw [shared a b (!a) b i h,shared (!a) b a (!b) i h]
    simp [left,right]
    omega
  by_cases f : i≥375430
  · rw [(layout a b).2 i f,(layout (!a) b).2 i f,(layout a (!b)).2 i f]
    have l := measurements.1
    simp [left,right]
    omega
  obtain ⟨k,hk⟩ : ∃k : Fin 13,i=origin+↑k.val := by
    have l := measurements.1
    exact ⟨⟨(i-origin).toNat,by omega⟩,by simp;omega⟩
  rw [hk,start,start,start]
  unfold left right
  simp only [Int.add_right_inj]
  exact (by decide +kernel : ∀a b,∀k : Fin 13,
    ((data a b).testBit k.val≠(data (!a) b).testBit k.val ↔
      (k.val:Int)=7 ∨ (k.val:Int)=10 ∨ (k.val:Int)=11) ∧
    ((data a b).testBit k.val≠(data a (!b)).testBit k.val ↔
      (k.val:Int)=2 ∨ (k.val:Int)=8)) a b k

theorem noShortcut (i : Int) : ¬∀a b,row a b i=answer a b := by
  intro h
  have d := (separation false false i).1.mp (by rw [h,h];decide)
  have e := (separation false false i).2.mp (by rw [h,h];decide)
  unfold left at d
  unfold right at e
  omega

end Rule30.QueueVeto.Distinct
