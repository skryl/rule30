import Rule30.DoubleRelayBobbinTrackHeddleHoldAlarm
import Rule30.Packet

/-! An eastern input selects between permanent low and high site-2 traces.
A certificate consists of a finite path of sets of prefixes. Both right
extensions are checked at each tick, and the width can shrink on the way
to an invariant for all later ticks. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Heddle.Switch
open Center.Reverse (word crop short)
set_option Elab.async false

/-- Both choices have the same initial 11 ticks. On the high branch the
sixth block has two highs, at offsets 3 and 7, before permanent high mode. -/
def ideal (b : Bool) (t : Nat) :=
  if t<11 then Hold.out true t else
  if b then
    if t<55 then Hold.out false t else
    if t<66 then (0x88:Nat).testBit (t%11) else Hold.out true t
  else Hold.out false t

structure Cell where
  w : Nat
  data : List Nat

def Cell.knows (u : Cell) (x : Row) := word x 0 u.w ∈ u.data

def link (b : Bool) (t : Nat) (u v : Cell) :=
  decide (3≤u.w ∧ v.w≤u.w) && u.data.all fun z =>
    let next (r : Nat) := Center.driven r ((pad (t%11)).testBit 2) % 2^v.w
    (z.testBit 2 == ideal b t) && v.data.contains (next z) &&
      v.data.contains (next (z+2^u.w))

def finish (b : Bool) (t : Nat) (u : Cell) : Bool :=
  decide (t%11=0) &&
    if b then decide (66≤t ∧ u.w=5) && u.data.all fun z => z==30
    else decide (11≤t ∧ u.w=36) && u.data.all (Hold.field false 0).contains

def check (b : Bool) : Nat → Cell → List Cell → Bool
  | t,u,[] => finish b t u
  | t,u,v::vs => link b t u v && check b (t+1) v vs

variable {x : Row} {b : Bool} {t : Nat} {u v : Cell}

theorem extension (x : Row) (n : Nat) :
    word x 0 (n+1)=word x 0 n ∨ word x 0 (n+1)=word x 0 n+2^n := by
  have e := crop x 0 n
  by_cases l : word x 0 (n+1)<2^n
  · rw [Nat.mod_eq_of_lt l] at e; exact Or.inl e
  have a := short x 0 (n+1)
  rw [Nat.pow_succ] at a
  rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at e
  exact Or.inr (by omega)

private theorem project (x : Row) {m n : Nat} (l : m≤n) :
    word x 0 m=word x 0 n%2^m := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow]
  by_cases g : i<m
  · rw [decide_eq_true g,Bool.true_and,Center.word_bit _ _ g,Center.word_bit _ _ (by omega)]
  have p := Nat.pow_le_pow_right (by decide : 0<2) (show m≤i by omega)
  rw [decide_eq_false g,Bool.false_and,Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..) p)]

private theorem advance (h : Ready x) (a : u.knows (run x t)) (d : link b t u v=true) :
    sample x t=ideal b t ∧ v.knows (run x (t+1)) := by
  simp only [link,Bool.and_eq_true,decide_eq_true_eq] at d
  have r := List.all_eq_true.mp d.2 _ a
  simp only [Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem] at r
  have l := d.1.1
  rw [Center.word_bit _ _ (by omega)] at r
  refine ⟨r.1.1,?_⟩
  have w := Center.Masks.word_next (run x t) (-1) u.w
  rw [show (-1+1:Int)=0 by decide,(h.always t).east] at w
  rw [Cell.knows,run,project _ d.1.2,w,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 d.1.2)]
  rcases extension (run x t) u.w with a|a
  · rw [a];exact r.1.2
  rw [a];exact r.2

private theorem enters (h : Ready x) (a : u.knows (run x t)) (d : finish b t u=true) :
    Hold.Safe (run x t) b ∧ (if b then 66 else 11)≤t ∧ t%11=0 := by
  rw [finish,Bool.and_eq_true,decide_eq_true_eq] at d
  have r : Ready (run x t) := start.mpr (by simpa only [d.1] using h.always t)
  cases b
  · simp only [Bool.false_eq_true,if_false,Bool.and_eq_true,decide_eq_true_eq] at d ⊢
    have e := List.all_eq_true.mp d.2.2 _ a
    rw [List.contains_iff_mem,d.2.1.2] at e
    exact ⟨⟨r,e⟩,d.2.1.1,d.1⟩
  simp only [if_true,Bool.and_eq_true,decide_eq_true_eq] at d ⊢
  have e := List.all_eq_true.mp d.2.2 _ a
  rw [beq_iff_eq,d.2.1.2] at e
  refine ⟨Hold.high r ?_ ?_ ?_,d.2.1.1,d.1⟩
  all_goals
    first
    | exact (Center.word_bit (run x t) 0 (by decide : 2<5)).symm.trans (by rw [e];decide)
    | exact (Center.word_bit (run x t) 0 (by decide : 3<5)).symm.trans (by rw [e];decide)
    | exact (Center.word_bit (run x t) 0 (by decide : 4<5)).symm.trans (by rw [e];decide)

theorem path (h : Ready x) {us : List Cell} (a : u.knows (run x t))
    (d : check b t u us=true) : ∀i≥t,sample x i=ideal b i := by
  induction us generalizing t u with
  | nil =>
    obtain ⟨safe,gt,m⟩ := enters h a d
    intro i l
    have g := safe.trace (i-t)
    rw [sample,←run_add,Nat.add_sub_of_le l,Hold.out,show (i-t)%11=i%11 by omega] at g
    cases b <;> simp only [Bool.false_eq_true,if_false,if_true] at gt
    · simpa only [sample,ideal,if_neg (by omega : ¬i<11),Bool.false_eq_true,if_false,Hold.out]
        using g
    simpa only [sample,ideal,if_neg (by omega : ¬i<11),if_true,if_neg (by omega : ¬i<55),
      if_neg (by omega : ¬i<66),Hold.out] using g
  | cons v vs ih =>
    rw [check,Bool.and_eq_true] at d
    obtain ⟨g,e⟩ := advance h a d.1
    intro i l
    by_cases z : i=t
    · rwa [z]
    exact ih e d.2 i (by omega)

/-- A checked prefix path reaches the full register invariant. -/
theorem protectedAt (h : Ready x) {us : List Cell} (a : u.knows (run x t))
    (d : check b t u us=true) : Hold.Safe (run x (t+us.length)) b := by
  induction us generalizing t u with
  | nil => exact (enters h a d).1
  | cons v vs ih =>
    rw [check,Bool.and_eq_true] at d
    have r := ih (advance h a d.1).2 d.2
    rw [List.length_cons,show t+(vs.length+1)=t+1+vs.length by omega]
    exact r

end Rule30.DoubleRelay.Bobbin.Track.Heddle.Switch
