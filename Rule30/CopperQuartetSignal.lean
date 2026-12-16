import Rule30.CopperQuartetCycles

/-! A recurring NOR from an actual raw command of the eight-phase queue. It is the middle high of a real triple on the reporting branch. -/
namespace Rule30.Copper.Quartet
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass
open Queue.Binary (age body parse elapsed Move)
open Queue.Fast (Clock shape)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Tower.Sentry.Canal hiding extra
open Pulse (Word)
open Ruler (frame)
open Track.Latch.Pair (payload)
open GuardFork (Socket)
open Chant (program)
open Track.Latch.Silence (front_pick selected_at)
open Track (Triple High)
open Track.Latch (Emitter)
set_option Elab.async false
set_option maxRecDepth 4096

def offset (x y : Bool) := if x && y then 118 else if x || y then 134 else 10
def target (x y : Bool) :=
  iterateSource CTS.next (Weave.start M.compile (fixed x y)) (offset x y)

set_option maxHeartbeats 2500000 in
private theorem computed : ∀x y : Bool,
    (target x y).tape.head?=some (nor x y) ∧ (target x y).tape.length≤82 :=
  by decide +kernel

variable (h n : Nat) (x y : Bool)

theorem resultAt : now h x y (K h n)=target x y := by
  change iterateSource CTS.next (root h x y) _=_
  by_cases a : nor x y=false
  · have f : ∃q,1170=date x y+168*q+offset x y := by
      cases x <;> cases y
      · contradiction
      · exact ⟨3,rfl⟩
      · exact ⟨4,rfl⟩
      exact ⟨0,rfl⟩
    obtain ⟨q,g⟩ := f
    rw [show K h n=(before h+date x y)+(168*(q+5*n)+offset x y) by unfold K;omega,
      plus _ (before h+date x y),boundary,plus,spin a]
    rfl
  obtain ⟨rfl,rfl⟩ : x=false ∧ y=false := by
    cases x <;> cases y <;> first | contradiction | exact ⟨rfl,rfl⟩
  rw [show K h n=(before h+440)+(40*(18+21*n)+10) by unfold K;omega,
    plus _ (before h+440),singleton,plus,Track.Latch.cycle]
  rfl

theorem signal : (now h x y (K h n)).tape.head?=some (nor x y) := by
  rw [resultAt];exact (computed x y).1

theorem bounded :
    Queue.Binary.elapsed p (tape h x y) (K h n)<2^(K h n+100) := by
  let w := (target x y).tape
  have t : w.length+1+3≤100 := by have g : w.length≤82 := (computed x y).2;omega
  have d := Nat.pow_le_pow_right (show 0<(2:Nat) by decide) t
  rw [Nat.pow_add,show 2^3=8 from rfl] at d
  have e : 2*body w+5<2^100 := by
    have := (Queue.Binary.bounds w).2
    have := Nat.two_pow_pos (w.length+1)
    omega
  change age (K h n) (now h x y (K h n)).tape-age 0 (tape h x y)<_
  rw [resultAt,age,Nat.pow_add]
  exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mul_lt_mul_of_pos_left e (Nat.two_pow_pos _))

theorem outcome :
    (∃i,Triple (root h x y) i) ↔ nor x y=true := by
  constructor
  · rintro ⟨i,e⟩
    by_cases a : nor x y=true
    · exact a
    exact False.elim (quiet h (Bool.eq_false_iff.mpr a) i e)
  intro u
  obtain ⟨rfl,rfl⟩ : x=false ∧ y=false := by
    cases x <;> cases y <;> first | contradiction | exact ⟨rfl,rfl⟩
  exact ⟨_,(triple h 0).mpr rfl⟩

theorem recurring :
    (∃j,∀i,Triple (root h x y) (j+i) ↔ i%40=0) ↔ nor x y=true := by
  constructor
  · rintro ⟨j,g⟩
    exact (outcome h x y).mp ⟨_,(g 0).mpr rfl⟩
  intro u
  obtain ⟨rfl,rfl⟩ : x=false ∧ y=false := by
    cases x <;> cases y <;> first | contradiction | exact ⟨rfl,rfl⟩
  exact ⟨_,triple h⟩

end Rule30.Copper.Quartet
