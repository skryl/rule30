import Rule30.CompassQueueFlareBack

/-! A six-cell boundary certificate for arbitrary predecessors.
After one inverse tick the terminal value 42 and the continuing
value 10 have the same leading boundary. Every subsequent inverse
cycle moves that boundary 26 cells left in three ticks. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Rim
open Center (word_bit)
open Center.Reverse (word short invert invert_ok)

def Edge (x : Row) (a p : Int) (u : Nat) :=
  Base x a p ∧ word x a 6=u

def model (p : Int) (u : Nat) : Row := fun i =>
  if i<0 then bit (p+i) else u.testBit i.toNat

def Valid (p : Int) (u d : Nat) (q : Int) (v : Nat) :=
  0<d ∧ d≤32 ∧ q%143=(p-39-↑d)%143 ∧ v<64 ∧
  ∀ e : Fin 4, invert (word (model p u) (-31) 37) e.val 37%2^(32-d+6)=
    word (model q v) (↑d-32) (32-d+6)

instance (p : Int) (u d : Nat) (q : Int) (v : Nat) : Decidable (Valid p u d q v) := by
  unfold Valid;infer_instance

variable {x : Row} {a p q : Int} {u d v : Nat}

theorem extend (e : Edge x a p u) (i : Int) (g : i<a+6) :
    x i=model p u (i-a) := by
  rw [model]
  split
  · exact e.1 i (by omega)
  rw [←e.2,word_bit _ _ (by omega),show a+↑(i-a).toNat=i by omega]

theorem previous (e : Edge (Rule30.step x) a p u) (h : Valid p u d q v) :
    Edge x (a-↑d) q v := by
  obtain ⟨lo,hi,f,s,g⟩ := h
  have b := Back.prior e.1
  have w : word (Rule30.step x) (a-32+1) 37=word (model p u) (-31) 37 := by
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases r : j<37
    · rw [word_bit _ _ r,word_bit _ _ r,extend e _ (by omega)]
      congr 1
      omega
    have a := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_gt r)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..) a),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..) a)]
  have z := g ⟨word x (a-32+↑(37:Nat)) 2,short ..⟩
  dsimp only at z
  rw [←w,invert_ok] at z
  have t (i : Int) (l : a-32≤i) (k : i<a-↑d+6) : x i=model q v (i-(a-↑d)) := by
    let j := (i-(a-32)).toNat
    have m : j<32-d+6 := by unfold j;omega
    have r := congrArg (fun y : Nat => y.testBit j) z
    dsimp only at r
    rw [Nat.testBit_mod_two_pow,decide_eq_true m,Bool.true_and,
      word_bit _ _ (by omega),word_bit _ _ m,
      show a-32+↑j=i by unfold j;omega,
      show ↑d-32+↑j=i-(a-↑d) by unfold j;omega] at r
    exact r
  constructor
  · intro i gi
    by_cases z : i<a-32
    · rw [b _ z]
      exact same (by omega)
    rw [t _ (by omega) (by omega),model,if_pos (by omega)]
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases l : i<6
  · rw [word_bit _ _ l,t _ (by omega) (by omega),model,if_neg (by omega),
      show (a-↑d+↑i-(a-↑d)).toNat=i by omega]
  have m := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_gt l)
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..) m),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le s m)]

private theorem start : Valid 53 42 4 10 41 := by decide +kernel
private theorem next : Valid 53 10 4 10 41 := by decide +kernel
private theorem middle : Valid 10 41 15 99 30 := by decide +kernel
private theorem finish : Valid 99 30 7 53 10 := by decide +kernel

def offset (k : Nat) : Int :=
  26*↑(k/3)+(if k%3=0 then 0 else if k%3=1 then 4 else 19)
def phase (k : Nat) : Int := if k%3=0 then 53 else if k%3=1 then 10 else 99
def label (k : Nat) : Nat :=
  if k=0 then 42 else if k%3=0 then 10 else if k%3=1 then 41 else 30

theorem reverse (k : Nat) (h : Edge (Rule30.step x) (a-offset k) (phase k) (label k)) :
    Edge x (a-offset (k+1)) (phase (k+1)) (label (k+1)) := by
  by_cases z : k=0
  · subst k
    rw [show a-offset 0=a by unfold offset;simp] at h
    exact previous h start
  rcases show k%3=0 ∨ k%3=1 ∨ k%3=2 by omega with b|b|b
  · rw [show a-offset (k+1)=a-offset k-↑(4:Nat) by unfold offset;repeat' first | split | omega]
    have e : Edge (Rule30.step x) (a-offset k) 53 10 := by simpa [label,phase,z,b] using h
    simpa [phase,label,show (k+1)%3=1 by omega] using previous e next
  · rw [show a-offset (k+1)=a-offset k-↑(15:Nat) by unfold offset;repeat' first | split | omega]
    have e : Edge (Rule30.step x) (a-offset k) 10 41 := by simpa [label,phase,z,b] using h
    simpa [phase,label,show (k+1)%3=2 by omega] using previous e middle
  rw [show a-offset (k+1)=a-offset k-↑(7:Nat) by unfold offset;repeat' first | split | omega]
  have e : Edge (Rule30.step x) (a-offset k) 99 30 := by simpa [label,phase,z,b] using h
  simpa [phase,label,show (k+1)%3=0 by omega] using previous e finish

theorem earlier {k : Nat} (h : Edge (run x k) a 53 42) :
    Edge x (a-offset k) (phase k) (label k) := by
  induction k generalizing x with
  | zero => simpa [offset,phase,label] using h
  | succ k ih =>
    rw [Nat.add_comm k 1,run_add] at h
    exact reverse k (ih h)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Rim
