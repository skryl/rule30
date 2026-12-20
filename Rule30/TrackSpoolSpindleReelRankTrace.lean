import Rule30.TrackSpoolSpindleReelRankTwo

/-!
Relate physical survivor ordinals to the alphabet compiler. An even
entry lane visits one short symbol tape. Widths of its frames give a
valid template. The subsequent command uses that template without
any list of the visited mark positions.
-/
namespace Rule30.TrackSpool.Spindle.Reel.Rank
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Pass (retained)
open Burst (took)
set_option maxHeartbeats 4100000
set_option maxRecDepth 3600

theorem retainedIndex (k i : Nat) (w : Word) :
    (retained k 0 w)[i]?=w[2^k*i]? := by
  induction k generalizing i with
  | zero => rw [Pass.kept,Nat.pow_zero,Nat.one_mul]
  | succ k ih => rw [Pass.turn,Track.thin_at,ih,Nat.pow_succ,Nat.mul_assoc]

theorem tookPick (k : Nat) (w : Word) :
    took k 0 w=Track.pick (2^(k+1)) (2^k) w := by
  rw [Burst.chosen]
  apply List.ext_getElem?
  intro i
  rw [Track.thin_tail,retainedIndex,Track.pick_at_of_pos (Nat.two_pow_pos _),
    Nat.pow_succ,Nat.mul_assoc,Nat.mul_add,Nat.mul_one]

variable {α : Type} (a : Track.Alphabet α) (c : Track.Controller α)

def scale := a.h+3
def template (v : List (Track.Sym α)) := v.map (Track.width c a.B)

theorem templateFit (v : List (Track.Sym α)) : Fits (template a c v) (a.tape c [true] v) := by
  induction v with
  | nil => exact Fits.empty
  | cons s v ih =>
    rw [template,List.map_cons,a.tape_cons,Track.Alphabet.block]
    apply Fits.add _ ih
    by_cases g : s=.junk
    · subst s;exact Nat.le_refl _
    have := a.inside s
    have := Track.width_lo c a.B g
    omega

theorem stride :
    Track.Lane.even.stride a.B=2^(scale a+1) ∧
    Track.Lane.even.offset a.B=2^(scale a) := by
  rw [Track.Lane.stride,Track.Lane.offset,Track.Alphabet.B,scale,show a.h+3+1=a.h+1+3 by omega,
    show a.h+3=a.h+1+2 by omega,Nat.pow_add 2 (a.h+1) 3,Nat.pow_add 2 (a.h+1) 2]
  exact ⟨Nat.mul_comm _ _,Nat.mul_comm _ _⟩

theorem multiple : 2^(scale a+1)∣(a.program c).length := by
  rw [←(stride a).1,Track.Alphabet.program_length]
  exact (a.sound c).stride _

variable {v t u : List (Track.Sym α)}

theorem entry (h : Track.Trace c (a.extra c) .even v t) :
    Width (a.raw c v) (scale a) ∧
    took (scale a) 0 (a.raw c v)=a.tape c [true] t ∧
    generated (a.program c) (scale a) (a.raw c v)=a.raw c t := by
  have e := a.end_offset c h
  have y := a.scan_live c h rfl
  rw [Track.Alphabet.scan,(stride a).1,(stride a).2,←tookPick] at y
  rw [(stride a).1,(stride a).2] at e
  refine ⟨⟨a.h+2,Track.finish_mod e,rfl⟩,y,?_⟩
  rw [generated,y,Track.Alphabet.restore]
  rfl

theorem valid (h : Track.Trace c (a.extra c) .even v t)
    (e : Track.Trace c (a.extra c) .even t u) :
    Valid (a.program c) (a.raw c v) (template a c t) (scale a) (scale a) := by
  obtain ⟨a₁,a₂,a₃⟩ := entry a c h
  refine ⟨a₁,?_,?_,multiple a c⟩
  · rw [a₂];exact templateFit ..
  rw [a₃];exact (entry a c e).1

theorem simulated (h : Track.Trace c (a.extra c) .even v t)
    (e : Track.Trace c (a.extra c) .even t u) :
    let n := scale a
    let P := a.program c
    let w := a.raw c v
    let x := seed P (template a c t) n n w
    let d := Switch.source P w
    (∀i,i≤limit n n → observe P x n n w.length i=
      iterateSource CTS.next d (Code.elapsed d i)) ∧
    observe P x n n w.length (cost n)=Switch.source P (a.raw c t) ∧
    observe P x n n w.length (limit n n)=Switch.source P (a.raw c u) := by
  have g := physical (valid a c h e)
  rw [(entry a c h).2.2,(entry a c e).2.2] at g
  exact g

end Rule30.TrackSpool.Spindle.Reel.Rank
