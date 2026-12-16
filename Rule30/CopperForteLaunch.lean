import Rule30.CopperForteLane

/-! Seven commands after the tested phase-five head, a genuine phase-four write starts with the same tape length on both branches. The preparation uses only the initial prefix projections. -/
namespace Rule30.Copper.Forte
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

def current (a b : Nat) := Verse.chosen a b+7
def length (a b : Nat) := extent Verse.P ((Verse.count a b+1)/2) (cursor a) (total a)

theorem next (a b : Nat) :
    current a b=Verse.sweep Verse.depth (Verse.count a b)+8*cursor a := by
  unfold current Verse.chosen Verse.rank cursor number
  omega

theorem quotient {a b : Nat} {v : Bool} (h : Scale.Valid a b v) :
    (Verse.word a b v).length=2^Verse.depth*Verse.count a b := by
  rcases h with p|⟨rfl,rfl⟩
  · exact Verse.size p v
  rw [Verse.count,Nat.mul_succ,←Nat.mul_assoc,show 2^Verse.depth*4=2^(Verse.depth+2) by
    rw [Nat.pow_add],←Verse.modulus a a true]
  exact (Nat.div_add_mod _ _).symm

theorem reduced {a b : Nat} {v : Bool} (h : Scale.Valid a b v) :
    (half (Verse.word a b v)).length=(Verse.count a b+1)/2 := by
  rw [half,Verse.reduced,Track.thin_length,Track.pick_length_of_dvd
    (Nat.two_pow_pos _) (Nat.two_pow_pos _) _ (quotient h) (Nat.dvd_mul_right _ _),
    Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]

theorem launch {a b : Nat} {v : Bool} (h : Scale.Valid a b v) :
    Composing (iterateSource CTS.next (Verse.root a b v) (current a b)) (length a b) := by
  have z := crossing Verse.P _ _ (digits h).1
  rw [reduced h,(digits h).2] at z
  rw [next,plus,Verse.root,Verse.phaseFour _ _ _ _ (quotient h) (by unfold Verse.count;omega)]
  exact z

theorem late {a b : Nat} {v : Bool} (h : Scale.Valid a b v) :
    (Verse.tape a b v).length+3≤Verse.chosen a b := by
  rw [Verse.tape,Weave.length,quotient h,Verse.chosen,Verse.rank,Verse.sweep]
  have t : 1≤Verse.count a b := Nat.succ_pos _
  have d : 2^Verse.depth*Verse.count a b=(2^Verse.depth-1)*Verse.count a b+Verse.count a b := by
    have e : 2^Verse.depth-1+1=2^Verse.depth := Nat.sub_add_cancel (Nat.two_pow_pos Verse.depth)
    have f := congrArg (· * Verse.count a b) e
    dsimp only at f
    rw [Nat.add_mul,Nat.one_mul] at f
    exact f.symm
  rw [Nat.mul_assoc 40]
  omega

end Rule30.Copper.Forte
