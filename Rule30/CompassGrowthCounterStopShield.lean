import Rule30.CompassGrowthCounterStopGate
import Rule30.CompassGrowthCounterSeed
import Rule30.CompassQueueFlareSend

/-!
Put the generic period-143 stationary shield just below the
auxiliary ray. The shield uses the same physical bit as the Y
tests, and all the rays read by the transfer are retained forever.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Stop
open Queue.Flare (Socket bit terminal)
open Center (word_bit)
open Center.Reverse (short)
open Ruler (frame)

def detector : Detector := ⟨-2,[false,false,true,true],by decide⟩
def alarm (n : Nat) := 26*(n+1)

theorem fires (z : Row) : detector.fires z ↔ Queue.Flare.lit z := by
  constructor
  · intro h
    exact ⟨h ⟨0,by decide⟩,h ⟨1,by decide⟩,h ⟨2,by decide⟩,h ⟨3,by decide⟩⟩
  rintro ⟨a,b,c,d⟩ ⟨i,hi⟩
  change i<4 at hi
  have e : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
  rcases e with rfl|rfl|rfl|rfl
  · exact a
  · exact b
  · exact c
  exact d

def left (n : Nat) := Queue.Flare.gate n
def offset (n : Nat) := terminal n-(layout n).aux 0

def seed (x y : Nat) : Row := fun i =>
  let n := x+y
  let q := layout n
  if i<left n then bit (18+(i-left n))
  else if i<terminal n then (48:Nat).testBit (i-left n).toNat
  else row q y (beginAt q x) (i-offset n)

theorem socket (x y : Nat) : Socket (seed x y) (x+y) := by
  constructor
  · intro i hi
    exact if_pos hi
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases a : i<7
  · rw [word_bit _ _ a,seed]
    simp only [left,terminal,if_neg (show ¬Queue.Flare.gate (x+y)+↑i<Queue.Flare.gate (x+y)
      by omega),if_pos (show Queue.Flare.gate (x+y)+↑i<Queue.Flare.gate (x+y)+7 by omega),
      show (Queue.Flare.gate (x+y)+↑i-Queue.Flare.gate (x+y)).toNat=i by omega]
  have h := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_gt a)
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..) h),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 48<2^7) h)]

def view (n t : Nat) (z : Row) := PhaseReader.atSite z (offset n+↑t)

theorem installed_rays (x y : Nat) :
    let n := x+y
    let q := layout n
    ∀ i≥q.aux 0, PhaseReader.atSite (seed x y) (offset n) i=row q y (beginAt q x) i := by
  dsimp only
  intro i hi
  have e : left (x+y)+7=terminal (x+y) := rfl
  rw [PhaseReader.atSite,seed]
  rw [if_neg (by unfold offset;omega),if_neg (by unfold offset;omega),
    show offset (x+y)+i-offset (x+y)=i by omega]

theorem retained (x y t : Nat) :
    let n := x+y
    let q := layout n
    ∀ i≥q.aux 0, view n t (run (seed x y) t) i=frame (row q y (beginAt q x)) t i := by
  dsimp only
  intro i hi
  have g := Ruler.same (installed_rays x y) t i hi
  rw [frame,PhaseReader.shift] at g
  rw [view,PhaseReader.atSite,show offset (x+y)+↑t+i=offset (x+y)+(i+↑t) by omega]
  exact g

theorem shared (x y : Nat) :
    seed x y (terminal (x+y))=(!odd y) := by
  let n := x+y
  let q := layout n
  have e := installed_rays x y _ (Int.le_refl _)
  rw [PhaseReader.atSite,offset,Int.sub_add_cancel] at e
  rw [e]
  exact selector q y (installed q y x rfl).1

theorem quiet (x y : Nat) (b : odd y=false) :
    ¬detector.eventually (seed x y) := by
  rintro ⟨t,h⟩
  exact (socket x y).silent (by rw [shared,b];rfl) ⟨t,(fires _).mp h⟩

theorem signal (x y : Nat) (b : odd y=true) :
    detector.fires (run (seed x y) (alarm (x+y))) ∧
      ∀ t<alarm (x+y), ¬detector.fires (run (seed x y) t) := by
  have a := (socket x y).sent (by rw [shared,b];rfl)
  exact ⟨(fires _).mpr a.1,fun t ht h => a.2 t ht ((fires _).mp h)⟩

theorem detector_iff (x y : Nat) : detector.eventually (seed x y) ↔ y%2=1 := by
  cases b : odd y
  · exact iff_of_false (quiet x y b) (of_decide_eq_false b)
  exact iff_of_true ⟨_,(signal x y b).1⟩ (of_decide_eq_true b)

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Stop
