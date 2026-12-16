import Rule30.CopperAnthemResult
import Rule30.DoubleRelayBobbinTrackMirrorTape

/-! Every projected digit in the first Latch controller sweep is a genuine phase-five command. Its rank depends only on the initial word length, the lane and the projection index. -/
namespace Rule30.Copper.Verse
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
open Track.Latch.Script (alphabet controller)
open Track.Latch.Silence (front_pick selected_at)
open Track (Triple High)

set_option Elab.async false
set_option maxRecDepth 6200

def sweep (h n : Nat) := 40*(2^h-1)*n+20*n
def rank (h n i : Nat) := sweep h n+(8*(2*i+1)+1)
def reduced (w : Word) (h : Nat) := Track.thin (Track.pick (2^h) 0 w)
def source (P w : Word) := Track.Latch.initial P w

theorem phaseFour (P w : Word) (h n : Nat)
    (l : w.length=2^h*n) (odd : n%2=1) :
    iterateSource CTS.next (source P w) (sweep h n)=
      Weave.start (Track.Latch.machine P).compile (true,reduced w h) := by
  let u := Track.pick (2^h) 0 w
  have a : u.length=n := by
    unfold u
    rw [Track.pick_length_of_dvd (Nat.two_pow_pos h) (Nat.two_pow_pos h) w l
      (Nat.dvd_mul_right _ _),Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
  have b : Weave.cost (Track.Latch.machine P).compile (false,u)=20*n := by
    rw [Track.Latch.Silence.price,a]
  rw [source,sweep,plus,(selected_at P w h n l).2,←b]
  change iterateSource CTS.next (Weave.start (Track.Latch.machine P).compile (false,u)) _=_
  rw [Weave.step,Weave.Machine.exactly,Track.Latch.halve,a,decide_eq_true odd]
  rfl

theorem record (w : Word) (b : Bool) (i : Nat) (p : w[i]?=some b) :
    (Weave.input w)[8*i+1]?=some b := by
  induction w generalizing i with
  | nil => simp at p
  | cons v w ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at p
      subst b;cases v <;> rfl
    | succ i =>
      rw [List.getElem?_cons_succ] at p
      rw [Weave.input,List.flatMap_cons,←Weave.input,List.getElem?_append_right
        (by rw [show (Weave.letter v).length=8 by cases v <;> rfl];omega),
        show (Weave.letter v).length=8 by cases v <;> rfl,show 8*(i+1)+1-8=8*i+1 by omega,ih i p]

theorem fifth (P w : Word) (h n i : Nat) (b : Bool)
    (l : w.length=2^h*n) (odd : n%2=1)
    (d : (Track.pick (2^(h+2)) (2^(h+1)) w)[i]?=some b) :
    let z := iterateSource CTS.next (source P w) (rank h n i)
    z.phase.val=5 ∧ z.tape.head?=some b := by
  have u : (reduced w h)[2*i+1]?=some b := by
    rw [reduced,Track.thin_at,Track.pick_at_of_pos (Nat.two_pow_pos _)]
    rw [Track.pick_at_of_pos (Nat.two_pow_pos _)] at d
    rwa [show 2^h*(2*(2*i+1))+0=2^(h+2)*i+2^(h+1) by
      rw [Nat.mul_add 2,Nat.mul_add (2^h),Nat.mul_one,←Nat.mul_assoc,Nat.pow_succ,
        Nat.pow_add,Nat.pow_one,Nat.add_zero,←Nat.mul_assoc _ 2 i]]
  let v := Weave.start (Track.Latch.machine P).compile (true,reduced w h)
  have r : v.tape[8*(2*i+1)+1]?=some b := record _ _ _ u
  have t := Track.Timing.cut v _ (List.getElem?_eq_some_iff.mp r).choose
  dsimp only
  rw [rank,plus,phaseFour _ _ _ _ l odd]
  exact ⟨by rw [t.1];change (4+(8*(2*i+1)+1))%8=5;omega,t.2.trans r⟩

end Rule30.Copper.Verse
