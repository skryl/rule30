import Rule30.WatchHeadCanalLanePlanes

/-! Transfer the temporal-column certificates to actual Rule 30
rows. Stretch the clock while preserving the same high-ray cycle. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Lane
open Ruler (frame)
set_option exponentiation.threshold 40000

private theorem copiesBit {z : Nat} (h : z<2^18) (k t : Nat) :
    (copies z k).testBit t=(decide (t<18*2^k) && z.testBit (t%18)) := by
  induction k generalizing t with
  | zero =>
    rw [copies,Nat.pow_zero,Nat.mul_one]
    by_cases l : t<18
    · rw [decide_eq_true l,Bool.true_and,Nat.mod_eq_of_lt l]
    rw [decide_eq_false l,Bool.false_and]
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega)))
  | succ k ih =>
    rw [copies,Nat.testBit_or,Nat.testBit_shiftLeft,ih,ih,Nat.pow_succ]
    by_cases l : t<18*2^k
    · rw [decide_eq_true l,decide_eq_true (by omega : t<18*(2^k*2)),
        decide_eq_false (by omega : ¬18*2^k≤t),Bool.false_and,Bool.or_false]
    rw [decide_eq_false l,Bool.false_and,Bool.false_or,decide_eq_true (by omega : 18*2^k≤t),
      Bool.true_and,show (t-18*2^k)%18=t%18 by omega]
    simp only [show (t-18*2^k<18*2^k) ↔ (t<18*(2^k*2)) by omega]

variable {z u w : Nat} {x : Row} {a : Int}

private theorem boundary {t i : Nat} (l : t<span) (p : 21≤i) (q : i<23) :
    (column z i).testBit t=rail t i := by
  have b : ∀ t : Fin 18,
      (0x2d554:Nat).testBit t.val=rail t.val 21 ∧
      (0x3356a:Nat).testBit t.val=rail t.val 22 := by decide +kernel
  rw [railEq (t:=t) (r:=t%18) (j:=i) (by omega) rfl]
  rcases show i=21 ∨ i=22 by omega with rfl|rfl
  · rw [column,if_neg (by decide),show 21-21=0 by decide,pair]
    rw [copiesBit (by decide),decide_eq_true (show t<18*2^11 from l),Bool.true_and]
    exact (b ⟨t%18,by omega⟩).1
  rw [column,if_pos rfl,pair]
  rw [copiesBit (by decide),decide_eq_true (show t<18*2^11 from l),Bool.true_and]
  exact (b ⟨t%18,by omega⟩).2

private theorem tick {t i : Nat} (g : valid z) (l : t<span) (p : i<21) :
    (column z i).testBit (t+1)=localRule ((column z i).testBit t)
      ((column z (i+1)).testBit t) ((column z (i+2)).testBit t) := by
  have a := congrArg (fun v => Nat.testBit v t) (g ⟨i,p⟩).2
  simp only [Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and,Nat.testBit_shiftRight,
    Nat.testBit_xor,Nat.testBit_or,Nat.add_comm 1 t] at a
  exact a

theorem witnessed (g : valid z) (l : u≤span) (i : Nat) (p : i<21) :
    body u (walk z u) i=(column z i).testBit u := by
  induction u generalizing i with
  | zero => rw [walk,body,if_pos p];exact (g ⟨i,p⟩).1.symm
  | succ t ih =>
    have e (j : Nat) (q : j<23) : body t (walk z t) j=(column z j).testBit t := by
      by_cases b : j<21
      · exact ih (by omega) _ b
      rw [body,if_neg b,boundary (by omega) (by omega) q]
    rw [walk,update,e _ (by omega),e _ (by omega),e _ (by omega),tick g (by omega) p]

theorem High.check (h : High x a 0 z) (v : valid z) (l : u≤span) (p : seen z u w) :
    High (Ruler.frame x u) a u w := by
  intro i
  rw [h.frame]
  by_cases e : i<21
  · rw [witnessed v l _ e,body,if_pos e]
    exact p ⟨i,e⟩
  rw [body,body,if_neg e,if_neg e]

theorem High.repeat (h : High x a 0 z) (v : valid z) (p : seen z span z) (k : Nat) :
    High (Ruler.frame x (span*k)) a 0 z := by
  induction k with
  | zero => rw [Nat.mul_zero,Ruler.origin];exact h
  | succ k ih => rw [Nat.mul_succ,Ruler.add];exact (ih.check v (Nat.le_refl _) p).reset (by decide)

def P (m : Nat) := 18+span*(533*m)
def T (m : Nat) := P m*3545

theorem High.reading (h : High x a 0 z) (v : valid z) (r : seen z span z) (m n k : Nat)
    (e : 18*n=span*k+u) (l : u≤span) (p : seen z u w) :
    High (Ruler.frame x (P m*n)) a u w := by
  rw [P,Nat.add_mul,e,Nat.mul_assoc span,Nat.add_comm (span*k+u),
    ←Nat.add_assoc,←Nat.mul_add,Ruler.add]
  exact (h.repeat v r _).check v l p

theorem High.sample (h : High x a 0 seed) (m n k : Nat)
    (e : 18*n=span*k+u) (l : u≤span) (p : seen seed u w) :
    High (Ruler.frame x (P m*n)) a 0 w := by
  have b := h.reading sound points.2.2.2.2.2.2.2.2.2 m n k e l p
  apply b.reset
  unfold span at e
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Lane
