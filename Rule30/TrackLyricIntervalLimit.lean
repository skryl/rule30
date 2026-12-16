import Rule30.TrackLyricIntervalAlarm

/-! Scope of the one-bit quotient. Every eligible width through 21 works
without a promise on the selected letters. At width 25 there is a genuine
false alarm outside the interval family. All subsequent reports agree
with a genuine positive at the same width. -/
namespace Rule30.TrackLyric.Interval
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
open Penta.Toll.East.StrikeGrid.Fifo
open Weave (State Machine)
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 2400

theorem reset (s : Word) (l : s.length≤5) :
    0<s.count false → (step.state (false,produced s) 6).2.length=1 := by
  match s with
  | [] => decide +kernel
  | [a] => cases a <;> decide +kernel
  | [a,b] => cases a <;> cases b <;> decide +kernel
  | [a,b,c] => cases a <;> cases b <;> cases c <;> decide +kernel
  | [a,b,c,d] => cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel
  | [a,b,c,d,e] => cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide +kernel

  | _::_::_::_::_::_::_ => simp only [List.length_cons] at l;omega

variable {w : Word}

theorem necessary (h : w.length%4=1) (l : 5≤w.length) (r : rings w) :
    0<(selected w).count false := by
  apply Nat.pos_of_ne_zero
  intro z
  have s : selected w=band (selected w).length 0 0 := by
    rw [band,show DoubleRelay.Bobbin.Track.Z 0=[] by rfl,
      show ones 0=[] by rfl,List.append_nil,List.append_nil]
    apply List.eq_replicate_of_mem
    intro v a
    cases v with
    | false => exact False.elim (List.not_mem_of_count_eq_zero z a)
    | true => rfl
  exact Nat.lt_irrefl _ ((criterion h s l).mp r)

theorem small (h : w.length%4=1) (l : 5≤w.length) (u : w.length≤21) :
    rings w ↔ 0<(selected w).count false := by
  refine ⟨necessary h l,?_⟩
  intro g
  have v := reset (selected w) (by rw [selected,pick_length];omega) g
  apply (Latch.occurs payload (false,w) (List.ne_nil_of_length_pos (by omega : 0<w.length))).mpr
  refine ⟨2+6,?_⟩
  change (step.state (false,w) (2+6)).2.length=1
  rw [Machine.advance,second _ h]
  exact v

theorem exactShort (h : w.length%4=1) (l : 5≤w.length) (u : w.length≤21)
    (east : Word) (t : Nat) :
    Plate.alarm.fires (run ((mount w).row east) t) ↔ rings w ∧ dates w 69537 t := by
  rw [mount,Positive.criterion,(layout true w h).2,(layout true w h).1,small h l u]
  rfl

def miss : Word := List.replicate 10 false++true::List.replicate 14 false
def hit : Word := List.replicate 25 false

theorem looping : ¬rings miss := by
  rintro ⟨j,t⟩
  apply Latch.quiet payload (false,miss) _ j t
  intro k
  change 2≤(step.state (false,miss) k).2.length
  by_cases a : k<3
  · have b := Latch.wide payload (false,miss) k
    change 25≤2^k*(step.state (false,miss) k).2.length at b
    have c : 2^k≤4 := Nat.pow_le_pow_right (by decide) (by omega : k≤2)
    exact Nat.le_of_not_gt fun y => by
      have g := Nat.mul_le_mul_right (step.state (false,miss) k).2.length c
      omega
  have z : step.state (false,miss) 3=(false,block 1 0 0) := by decide +kernel
  rw [show k=3+(k-3) by omega,Machine.advance,z]
  exact thick _ _ (by decide) _

theorem alias (east : Word) (t : Nat) :
    ¬rings miss ∧ rings hit ∧
    (Plate.alarm.fires (run ((mount miss).row east) t) ↔ dates hit 69537 t) ∧
    (Plate.alarm.fires (run ((mount hit).row east) t) ↔ dates hit 69537 t) := by
  have q : selected hit=band 0 6 0 := by decide +kernel
  have y : rings hit := (criterion (by decide) q (by decide)).mpr (by decide)
  refine ⟨looping,y,?_,(plate (by decide) q (by decide) east t).trans (and_iff_right y)⟩
  rw [mount,Positive.criterion]
  apply (and_iff_right (by decide +kernel)).trans
  rw [show (pad true miss).length=width hit by decide +kernel]
  rfl

end Rule30.TrackLyric.Interval
