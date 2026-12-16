import Rule30.CopperRefrainResult
import Rule30.CopperQuartetAge

/-! A common initialization shift of four modulo eight. Both complete compiled tapes start with the same block. Bisection on the reference clock can retain this low residue. -/
namespace Rule30.Copper.Aria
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
open Track (Lane Sym)
open Track.Mirror (X Y Letter extra)
open Track.Latch.Script (alphabet controller)
open Track.Latch.Silence (front_pick selected_at)
open Track (Triple High)

set_option Elab.async false
set_option maxRecDepth 6200

open Track.Mirror (tape lead)

private theorem wide : 2≤Track.Mirror.lead.length := by
  let a := Track.Latch.enlarge alphabet
  have z := a.base
  have e := Track.width_lo controller a.B (by exact (by simp : Sym.cell true X≠.junk))
  rw [Track.Mirror.lead,Weave.length,List.length_append,Track.Mirror.block,
    Track.Alphabet.block_length]
  unfold a at *
  omega

theorem common (x y : Nat) : age 0 (tape x y)%8=age 0 Track.Mirror.lead%8 := by
  rw [Track.Mirror.form]
  simp only [List.append_assoc]
  generalize Track.Mirror.runs x y ++ _ = v
  rw [age,age,Queue.Binary.appended,Nat.pow_zero,Nat.one_mul,Nat.one_mul]
  have h : 2^2∣2^Track.Mirror.lead.length := Nat.pow_dvd_pow 2 wide
  obtain ⟨k,e⟩ := h
  rw [e,Nat.mul_assoc (2^2)]
  omega

theorem divisible (a b : Nat) : Scale.gap a b%8=0 := by
  have t : Verse.number a b true%8=age 0 Track.Mirror.lead%8 := common a b
  have f : Verse.number a b false%8=age 0 Track.Mirror.lead%8 := common b a
  rw [Scale.gap]
  cases Scale.first a b <;> simp only [Bool.not_false,Bool.not_true] <;> omega

private theorem keep (f : Nat → Bool) (d : Nat) (l : d%8=0) (n t : Nat) :
    t≤Unison.bisect f d n t ∧ Unison.bisect f d n t%8=t%8 := by
  induction n generalizing t with
  | zero => exact ⟨Nat.le_refl _,rfl⟩
  | succ n ih =>
    have s : d*2^n%8=0 := by rw [Nat.mul_mod,l,Nat.zero_mul]
    rw [Unison.bisect]
    split
    · exact ih t
    have g := ih (t+d*2^n)
    omega

theorem residue (q : Socket) (u : Word) (v : Bool) (d t : Nat)
    (l : d%8=0) (g : 2≤q.command) :
    t≤Verse.appointment q u v d (t+4) ∧
      (Verse.appointment q u v d (t+4)-t)%8=4 := by
  have p : 2^(q.command+1)%8=0 := Nat.mod_eq_zero_of_dvd
    (show 2^3∣2^(q.command+1) from Nat.pow_dvd_pow 2 (by omega))
  have k := keep (Verse.polarity q u v) d l (Verse.levels q.command d) (Verse.settle q u v (t+4))
  unfold Verse.appointment
  have h : t+4≤Verse.settle q u v (t+4) ∧ Verse.settle q u v (t+4)%8=(t+4)%8 := by
    unfold Verse.settle
    split
    · exact ⟨Nat.le_add_right _ _, by rw [Nat.add_mod,p,Nat.add_zero,Nat.mod_mod]⟩
    exact ⟨Nat.le_refl _,rfl⟩
  omega

end Rule30.Copper.Aria
