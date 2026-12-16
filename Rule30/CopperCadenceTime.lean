import Rule30.CopperCadenceSignal

/-! For all continuations of a given length the strike time and port are identical. Earlier triples are lost and reception occurs during the selected third high. -/
namespace Rule30.Copper.Cadence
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
open Chant (K wait seedTape extra delta)
open Track (Triple High)
open Track.Latch (Emitter)
set_option Elab.async false
set_option maxRecDepth 4096

variable (P : Word) (n : Nat) (z : Word)

theorem equalDate (z' : Word) (e : z.length=z'.length) :
    (rig P n z).tick=(rig P n z').tick ∧
      Chant.due (rig P n z)=Chant.due (rig P n z') ∧
      Chant.port (rig P n z)=Chant.port (rig P n z') := by
  have h : (rig P n z).tick=(rig P n z').tick := by
    unfold Socket.tick Socket.period Socket.power Socket.halves
    rw [width,width,e]
    rfl
  refine ⟨h,?_,?_⟩ <;> simp only [Chant.due,Chant.links,Chant.port,h]

theorem ord (j : Nat) (h : j<K n) : visit P n z true j<(rig P n z).tick := by
  have a : (Chant.rig P n).time seedTape j < (Chant.rig P n).tick := by
    rw [←Chant.begins]
    exact (Chant.rig P n).earlier _ (Chant.liveAll P n true _) h
  exact Nat.mul_lt_mul_of_pos_left (Nat.lt_of_mul_lt_mul_left a)
    (show 0<(rig P n z).period from Nat.two_pow_pos _)

theorem missed (m : Nat) (h : m≤n) :
    raw P n z true (40*m)=true ∧ raw P n z true (40*m+10)=true ∧
    raw P n z true (40*m+20)=true ∧ visit P n z true (40*m+20)<(rig P n z).tick ∧
    ∀t≤visit P n z true (40*m+20),¬Watched.alarm.fires (run (row P n z true) t) := by
  have g : 40*m+20<K n := by unfold K wait;omega
  have a := ord P n z _ g
  refine ⟨(high _ _ _ _ (by omega)).mpr (by omega),
    (high _ _ _ _ (by omega)).mpr (by omega),
    (high _ _ _ _ (by omega)).mpr (by omega),a,?_⟩
  intro t l
  apply (heard P n z).2
  unfold Chant.due;omega

open Chant (lengthAt)

theorem window :
    visit P n z true (K n+10)<Chant.due (rig P n z) ∧
    Chant.due (rig P n z)<visit P n z true (K n+11) := by
  have l := Chant.abundant n
  let p := (rig P n z).period
  have e : 0<p := Nat.two_pow_pos _
  have a : lengthAt n*529408-517<259*delta n := by unfold delta;omega
  have b : 259*delta n+332≤lengthAt n*1000000-517 := by unfold delta;omega
  have f := Nat.mul_lt_mul_of_pos_left a e
  have g := Nat.mul_le_mul_left p b
  rw [Nat.mul_add p, Nat.mul_left_comm p 259] at g
  rw [Nat.mul_left_comm p 259] at f
  have y : 0<(Chant.rig P n).period := Nat.two_pow_pos _
  have d : visit P n z true (K n+10)=p*(lengthAt n*529408-517) :=
    congrArg (p * ·) (Nat.eq_of_mul_eq_mul_left y (Chant.third P n))
  have k : p*(lengthAt n*1000000-517)≤visit P n z true (K n+11) :=
    Nat.mul_le_mul_left p (Nat.le_of_mul_le_mul_left (Chant.later P n) y)
  rw [d,Chant.due,Chant.links,Socket.tick]
  rw [show (rig P n z).elapsed=delta n from rfl]
  unfold p at *
  omega

end Rule30.Copper.Cadence
