import Rule30.CompassGrowthCounterRacePairTagShiftEchoQueue

/-!
During the first 2(m+1) generated groups every group replaces
a letter. Afterwards every even group does, and the odd groups
do so exactly on the marked branch. In particular, both the
first and second generated variable letters reach the head.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Shift
namespace Echo

def remaining (c m : Nat) (b : Bool) (i : Nat) :=
  if b then 2*c-1 else 2*c-1-(i-2*(m+1))/2

def limit (c m : Nat) := 2*(2*c+m)
def openGroup (c m : Nat) (b : Bool) (g : Nat) := b=true ∨ g<finalGroup m c

variable {n m c i j : Nat} {b : Bool} {v : Stream}

theorem width (a : room n m c) (h : b=true ∨ i<limit c m) :
    0<remaining c m b i := by
  unfold room at a;unfold limit at h
  cases b <;> simp [remaining] at h ⊢ <;> omega

theorem live_next (a : room n m c) (b : Bool) (v : Stream) (p : i<2*(m+1)) (w : Tape) :
    after (cfg (2*c+i) (pack b (letter c m v i++w))) 6 =
      cfg (2*c+i+1) (pack b (w++letter c m v (2*c-1+i))) := by
  unfold room at a
  rw [letter,if_pos p,letter]
  by_cases h : i%2=0
  · rw [if_pos h,if_neg (by omega),if_pos (by omega),Nat.add_sub_cancel_left]
    exact second (by omega) b _ _
  rw [if_neg h,if_neg (by omega),if_neg (by omega)]
  exact padding (by omega) b _

theorem late_next (b : Bool) (v : Stream) (c : Nat) (p : 2*(m+1)≤i) (w : Tape) :
    after (cfg (2*c+i) (pack b (letter c m v i++w))) 6 =
      cfg (2*c+i+1) (pack b (if b || decide (i%2=0) then w++A else w)) := by
  rw [letter,if_neg (by omega)]
  by_cases h : i%2=0
  · rw [if_neg (by omega),decide_eq_true h,Bool.or_true,if_pos rfl]
    exact second (g:=2*c+i) (by omega) b false w
  rw [decide_eq_false h,Bool.or_false]
  split
  · exact last (by omega) b _ _
  exact last (g:=2*c+i) (by omega) b false w

theorem intake_next (a : room n m c) (v : Stream) (h : b=true ∨ i<limit c m) :
    let w := series c m v i (remaining c m b i)
    let u := series c m v (i+1) (remaining c m b (i+1))
    after (cfg (2*c+i) (pack b w)) 6=cfg (2*c+(i+1)) (pack b u) := by
  have f := width a h
  dsimp only
  rw [show remaining c m b i=remaining c m b i-1+1 by omega,series,←Nat.add_assoc]
  by_cases p : i<2*(m+1)
  · have e : remaining c m b i=2*c-1 := by unfold remaining;split <;> omega
    have d : remaining c m b (i+1)=2*c-1-1+1 := by unfold remaining;split <;> omega
    rw [live_next a b v p,e,d,back,show i+1+(2*c-1-1)=2*c-1+i by omega]
  rw [late_next b v c (by omega)]
  unfold room at a
  unfold limit at h
  split
  · rename_i s
    simp only [Bool.or_eq_true,decide_eq_true_eq] at s
    have d : remaining c m b (i+1)=remaining c m b i-1+1 := by
      cases b <;> simp [remaining] at h s f ⊢ <;> omega
    have k : 2*c-1+2*m<i+1+(remaining c m b i-1) := by
      cases b <;> simp [remaining] at h s f ⊢ <;> omega
    rw [d,back,letter,if_neg (by omega),if_neg (by omega)]
  rename_i s
  simp only [Bool.or_eq_true,decide_eq_true_eq] at s
  have d : remaining c m b (i+1)=remaining c m b i-1 := by
    cases b <;> simp [remaining] at h s f ⊢ <;> omega
  rw [d]

theorem intake (a : room n m c) (v : Stream) (h : b=true ∨ i≤limit c m) :
    state c m b v (2*c+i)=
      cfg (2*c+i) (pack b (series c m v i (remaining c m b i))) := by
  induction i with
  | zero =>
    rw [Nat.add_zero,generated a,show remaining c m b 0=2*c-1 by simp [remaining]]
  | succ i ih =>
    rw [←Nat.add_assoc,advance,ih (h.imp_right (by omega)),Nat.add_assoc]
    exact intake_next a v (h.imp_right (by omega))

theorem post (a : room n m c) (v : Stream) (h : b=true ∨ i<limit c m) :
    ∃w,state c m b v (2*c+i)=cfg (2*c+i) (pack b (letter c m v i++w)) := by
  have f := width a h
  rw [intake a v (h.imp_right (by omega)),show remaining c m b i=remaining c m b i-1+1 by omega,series]
  exact ⟨_,rfl⟩

theorem empty (a : room n m c) (v : Stream) :
    state c m false v (finalGroup m c)=cfg (finalGroup m c) [] := by
  rw [show finalGroup m c=2*c+limit c m by unfold finalGroup limit;omega,
    intake a v (.inr (Nat.le_refl _)),
    show remaining c m false (limit c m)=0 by unfold room at a;simp [remaining,limit];omega,series]
  rfl

theorem rewritten (a : room n m c) (b : Bool) (v : Stream) (h : j≤m) :
    writes (source (input c m b v) (6*(2*c+2*j)+((if v j then 2 else 0)+b.toNat))) (V (v j)) := by
  have p : 2*j<limit c m := by unfold limit;unfold room at a;omega
  obtain ⟨w,d⟩ := post (b:=b) a v (.inr p)
  rw [state,source,letter,if_pos (by omega),if_pos (by omega),show 2*j/2=j by omega] at d
  rw [source,plus,d]
  exact add_second (by omega) _ _ _

theorem returned (a : room n m c) (b : Bool) (v : Stream) (h : j≤m) :
    (source (input c m b v) (6*(2*c+(2*c-1+2*j))+(4+b.toNat))).tape.head?=some (v j) := by
  have p : 2*c-1+2*j<limit c m := by unfold limit;unfold room at a;omega
  obtain ⟨w,d⟩ := post (b:=b) a v (.inr p)
  unfold room at a
  rw [state,source,letter,if_neg (by omega),if_pos (by omega),Nat.add_sub_cancel_left,
    show 2*j/2=j by omega] at d
  rw [source,plus,d]
  cases b <;> rfl

end Echo

end Shift

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
