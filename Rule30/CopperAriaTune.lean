import Rule30.CopperAriaBoard

/-! Use the same shift on the two counter orders. Only the unordered width and requested command index enter the calibration. No source evolution is evaluated. -/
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

variable (q : Socket) (a b : Nat)

def trial := Verse.appointment q (Verse.tape a b (Scale.first a b)) (Scale.first a b)
  (Scale.gap a b) (q.elapsed+4)
def shift := trial q a b-q.elapsed

theorem tuned (l : 2≤q.command) : q.elapsed≤trial q a b ∧ shift q a b%8=4 :=
  residue q _ _ _ _ (divisible a b) l

theorem pair {a b : Nat} (v : Bool) (h : a<b) (e : Verse.chosen a b≤q.command) :
    Unison.measure q (Verse.tape a b v) (trial q a b)=v := by
  have p := Verse.order h
  have l : Verse.difference a b≤2^(q.command+1) := by
    have r := Verse.small h (!Verse.early a b)
    have s := Nat.pow_le_pow_right (by decide : 0<(2:Nat))
      (show Verse.chosen a b≤q.command+1 by omega)
    unfold Verse.difference;omega
  obtain ⟨_,x,y⟩ := Verse.calibration q (Verse.tape a b (Verse.early a b))
    (Verse.tape a b (!Verse.early a b)) (Verse.early a b) (Verse.difference a b)
    (q.elapsed+4) (by unfold Verse.difference;omega) l
    (Nat.add_sub_of_le (Nat.le_of_lt p)).symm
  rw [trial,Scale.gap,Scale.order h]
  by_cases u : v=Verse.early a b
  · rw [u];exact x
  rw [Bool.eq_not_of_ne u]
  exact y

theorem square :
    Unison.measure q (Verse.tape a a true) (trial q a a)=true := by
  have w : Scale.first a a=true := decide_eq_true (Nat.le_refl (Verse.number a a true))
  have d : Scale.gap a a=0 := by
    rw [Scale.gap,w]
    exact Nat.sub_self (Verse.number a a true)
  rw [trial,d,w,Verse.appointment,Scale.noGap]
  exact (Scale.settled q _ _).2

theorem reading {a b : Nat} {v : Bool} (h : Scale.Valid a b v)
    (g : 2≤q.command) (e : Verse.chosen a b≤q.command) :
    run (install q (shift q a b) (Verse.tape a b v)) q.tick (Chant.port q)=v := by
  have z := tuned q a b g
  rw [install,Unison.readPort,Unison.measure,Socket.entry,shifted _ _ z.2,Nat.add_assoc,
    Nat.add_assoc,shift,Nat.sub_add_cancel z.1,←Nat.add_assoc]
  change Unison.measure q (Verse.tape a b v) (trial q a b)=v
  rcases h with f|⟨rfl,rfl⟩
  · exact pair q v f e
  exact square q _

end Rule30.Copper.Aria
