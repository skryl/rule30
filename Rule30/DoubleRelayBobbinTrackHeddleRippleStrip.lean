import Rule30.DoubleRelayBobbinTrackHeddleSwitchPath

/-! Short width certificates for three parts of an eleven-tick return.
They can be joined even if the eastern part of the row changes between
parts. The last certificate follows the public column to its high mode. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Heddle.Ripple
open Center.Reverse (word short)
open Switch (Cell)
set_option Elab.async false
set_option maxHeartbeats 850000
set_option maxRecDepth 1900

/-- A permitted value of the prefix through the end of a strip of ticks. -/
def Ends (x : Row) (u : Cell) := word x 0 u.w ∈ u.data

private def valid (f : Nat → Bool) (t : Nat) (u v : Cell) :=
  decide (3≤u.w ∧ v.w≤u.w) && u.data.all fun z =>
    let next (r : Nat) := Center.driven r ((pad (t%11)).testBit 2) % 2^v.w
    (z.testBit 2 == f t) && v.data.contains (next z) &&
      v.data.contains (next (z+2^u.w))

def check (f : Nat → Bool) (last : Cell) : Nat → Cell → List Cell → Bool
  | t,u,[] => valid f t u last
  | t,u,v::vs => valid f t u v && check f last (t+1) v vs

theorem project (x : Row) {m n : Nat} (l : m≤n) :
    word x 0 m=word x 0 n%2^m := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow]
  by_cases g : i<m
  · rw [decide_eq_true g,Bool.true_and,Center.word_bit _ _ g,Center.word_bit _ _ (by omega)]
  have p := Nat.pow_le_pow_right (by decide : 0<2) (show m≤i by omega)
  rw [decide_eq_false g,Bool.false_and,Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..) p)]

variable {x : Row} {t : Nat} {f : Nat → Bool} {u v : Cell} {vs : List Cell}

private theorem next (h : On x (t%11)) (a : Ends x u) (d : valid f t u v=true) :
    x 2=f t ∧ On (step x) ((t+1)%11) ∧ Ends (step x) v := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at d
  have r := List.all_eq_true.mp d.2 _ a
  simp only [Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem] at r
  have l := d.1.1
  rw [Center.word_bit _ _ (by omega)] at r
  refine ⟨r.1.1,?_,?_⟩
  · rw [show (t+1)%11=(t%11+1)%11 by omega]
    exact h.next (by omega)
  have w := Center.Masks.word_next x (-1) u.w
  rw [show (-1+1:Int)=0 by decide,h.east] at w
  rw [Ends,project _ d.1.2,w,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 d.1.2)]
  rcases Switch.extension x u.w with e|e
  · rw [e];exact r.1.2
  rw [e];exact r.2

/-- The start phase may differ from zero. The first two conclusions
establish the next physical state, and the third records every sample. -/
theorem strip (h : On x (t%11)) (a : Ends x u) (d : check f v t u vs=true) :
    On (run x (vs.length+1)) ((t+(vs.length+1))%11) ∧
    Ends (run x (vs.length+1)) v ∧
    ∀i<vs.length+1,sample x i=f (t+i) := by
  induction vs generalizing x t u with
  | nil =>
    obtain ⟨w,h',a'⟩ := next h a d
    refine ⟨h',a',?_⟩
    intro i l
    rw [List.length_nil] at l
    rw [show i=0 by omega]
    exact w
  | cons y ys ih =>
    rw [check,Bool.and_eq_true] at d
    obtain ⟨w,h',a'⟩ := next h a d.1
    obtain ⟨r,e,p⟩ := ih h' a' d.2
    rw [show step x=run x 1 by rfl,←run_add,
      show 1+(ys.length+1)=ys.length+1+1 by omega,
      show t+1+(ys.length+1)=t+(ys.length+1+1) by omega] at r
    rw [show step x=run x 1 by rfl,←run_add,
      show 1+(ys.length+1)=ys.length+1+1 by omega] at e
    refine ⟨r,e,?_⟩
    intro i l
    cases i with
    | zero => exact w
    | succ i =>
      rw [List.length_cons] at l
      have q := p i (by omega)
      rw [sample,show step x=run x 1 by rfl,←run_add,
        show 1+i=i+1 by omega,show t+1+i=t+(i+1) by omega] at q
      exact q

end Rule30.DoubleRelay.Bobbin.Track.Heddle.Ripple
