import Rule30.FlareBeamPlate
import Rule30.TrackOriginRoot

/-! A two-bit Shutter at phase 114. At offsets -2 and 0 are the
closed bit and payload. After two steps the complementary AND rails
occupy offsets -2 and -1. The western output is a pulse or a lock. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Duo.Shutter
open Rotor.Front.Pair.Compass.Queue.Flare
open Beam (Lock)
open Center.Reverse (short)
open Center.Reverse renaming word → wrd
set_option Elab.async false

def mask (u b : Bool) : Row := fun i =>
  if i< -2 then bit (114+i) else if i= -2 then !u else if i=0 then b else false

def Pin (x : Row) (a : Int) (u b : Bool) :=
  ∀i≤a+5,x i=mask u b (i-a)

variable {x : Row} {a : Int} {u b : Bool}

namespace Pin

theorem raw (g : Pin x a u b) : x (a-2)=(!u) ∧ x a=b := by
  rw [g _ (by omega),g _ (by omega),show a-2-a= -2 by omega,Int.sub_self]
  exact ⟨rfl,rfl⟩

theorem base (g : Pin x a u b) : Base x (a-2) 112 := by
  intro i l
  rw [g i (by omega),mask,if_pos (by omega),show 114+(i-a)=112+(i-(a-2)) by omega]

theorem localize (g : Pin x a u b) (t : Nat) (i : Int) (l : i+↑t≤5) :
    run x t (a+i)=run (mask u b) t i := by
  have f := light_cone (t:=t) (i:=a+i) (x:=x) (y:=fun j=>mask u b (j+ -a))
    (fun j _ k => g j (by omega))
  simp only [TrackOrigin.shifted,show a+i+ -a=i by omega] at f
  exact f

theorem segment (g : Pin x a u b) (t : Nat) (i : Int) (n : Nat) (l : i+↑t+↑n≤6) :
    wrd (run x t) (a+i) n=wrd (run (mask u b) t) i n := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases s : j<n
  · rw [Center.word_bit _ _ s,Center.word_bit _ _ s,Int.add_assoc,g.localize _ _ (by omega)]
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..)
        (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt s))),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..)
        (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt s)))]

theorem result (g : Pin x a u b) :
    run x 2 (a-2)=(!(u && b)) ∧ run x 2 (a-1)=(u && b) := by
  rw [Int.sub_eq_add_neg,Int.sub_eq_add_neg (b:=1),g.localize _ _ (by decide),
    g.localize _ _ (by decide)]
  cases u <;> cases b <;> decide +kernel

theorem before (g : Pin x a u b) : Base (run x 2) (a-4) 188 := by
  have q := (g.base.next (d:=true) (.inl rfl)).next (d:=true) (.inl rfl)
  change Base (run x 2) (a-2-1-1) 188 at q
  rwa [show a-2-1-1=a-4 by omega] at q

theorem blocked (g : Pin x a false b) : Lock x (a-3) 6 := by
  rw [Lock,show a-3-2=a+(-5) by omega]
  refine ⟨fun i l => ?_,?_⟩
  · rw [g.base _ (by omega)]
    exact same (by omega)
  rw [show x=run x 0 from rfl,g.segment 0 (-5) 9 (by decide)]
  cases b <;> decide +kernel

theorem rejected (g : Pin x a true false) : Lock (run x 2) (a-3) 8 := by
  rw [Lock,show a-3-2=a+(-5) by omega]
  refine ⟨fun i l => ?_,?_⟩
  · rw [g.before _ (by omega)]
    exact same (by omega)
  rw [g.segment 2 (-5) 9 (by decide)]
  decide +kernel

theorem sent (g : Pin x a true true) : Wave (run x 2) (a-2) 0 := by
  rw [Wave,show center (a-2) 0=a+(-2) by unfold center;omega]
  refine ⟨fun i l => ?_,?_⟩
  · by_cases q : i<a-4
    · rw [g.before _ q]
      exact same (by unfold phase;omega)
    rcases (show i=a+(-4) ∨ i=a+(-3) by omega) with rfl|rfl
    · rw [g.localize _ _ (by decide),show a+(-4)-(a+(-2))= -2 by omega];decide +kernel
    rw [g.localize _ _ (by decide),show a+(-3)-(a+(-2))= -1 by omega];decide +kernel
  rw [g.segment 2 (-2) 5 (by decide)]
  decide +kernel

end Pin
end Rule30.DoubleRelay.Bobbin.Track.Latch.Duo.Shutter
