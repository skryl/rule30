import Rule30.DoubleRelayBobbinWeaveParity

/-! Spacing bits by three or five preserves every parity order.
Sampling one running XOR after this spacing gives repeated bits.
A repeated block differs from the sparse block by a first
difference of a sum of shifted sparse blocks. -/
namespace Rule30.DoubleRelay.Bobbin.Weave.Prefix
set_option Elab.async false
set_option maxHeartbeats 2000000

def scale (p : Bool) : Nat := if p then 5 else 3
def spread (p : Bool) (x : Ray) : Ray :=
  fun i => if i%scale p=0 then x (i/scale p) else false
def hold (p : Bool) (x : Ray) : Ray := fun i => x (i/scale p)
def later (k : Nat) (x : Ray) : Ray := fun i => if k≤i then x (i-k) else false
def correction (p : Bool) (x : Ray) : Ray :=
  if p then add (later 1 x) (later 3 x) else later 1 x

theorem spread_sum (p : Bool) (x : Ray) : sum (spread p x)=hold p (sum x) := by
  funext i
  induction i with
  | zero => cases p <;> rfl
  | succ i ih =>
    rw [sum,ih,hold,hold,spread]
    split
    · rename_i h
      rw [show (i+1)/scale p=i/scale p+1 by cases p <;> simp [scale] at * <;> omega,sum]
    rename_i h
    rw [show (i+1)/scale p=i/scale p by cases p <;> simp [scale] at * <;> omega]
    simp

theorem later_spread (p : Bool) (x : Ray) (i k : Nat) (l : k<scale p) :
    later k (spread p x) i=if i%scale p=k then x (i/scale p) else false := by
  rw [later,spread]
  split
  · rename_i h
    have e : (i-k)%scale p=0 ↔ i%scale p=k := by cases p <;> simp [scale] at * <;> omega
    by_cases a : i%scale p=k
    · rw [if_pos (e.mpr a),if_pos a,
        show (i-k)/scale p=i/scale p by cases p <;> simp [scale] at * <;> omega]
    rw [if_neg (fun n => a (e.mp n)),if_neg a]
  rename_i h
  rw [if_neg (by cases p <;> simp [scale] at * <;> omega)]

theorem delay_later (k : Nat) (x : Ray) : delay (later k x)=later (k+1) x := by
  funext i
  cases i with
  | zero => rfl
  | succ i => simp [delay,later]

theorem delay_add (x y : Ray) : delay (add x y)=add (delay x) (delay y) := by
  funext i
  cases i <;> rfl

theorem difference (p : Bool) (x : Ray) :
    hold p x=add (spread p x)
      (add (correction p (spread p x)) (delay (correction p (spread p x)))) := by
  funext i
  cases p with
  | false =>
    simp only [correction,Bool.false_eq_true,if_false,delay_later,add,hold,
      later_spread false x i 1 (by decide),later_spread false x i 2 (by decide)]
    rw [spread]
    have a : i%scale false=0 ∨ i%scale false=1 ∨ i%scale false=2 := by simp [scale];omega
    rcases a with b|b|b <;> simp [b]
  | true =>
    simp only [correction,if_true,delay_add,delay_later,add,hold,
      later_spread true x i 1 (by decide),later_spread true x i 2 (by decide),
      later_spread true x i 3 (by decide),later_spread true x i 4 (by decide)]
    rw [spread]
    have a : i%scale true=0 ∨ i%scale true=1 ∨ i%scale true=2 ∨
        i%scale true=3 ∨ i%scale true=4 := by simp [scale];omega
    rcases a with b|b|b|b|b <;> simp [b]

theorem recover (x : Ray) : sum (add x (delay x))=x := by
  rw [sum_add,sum_delay]
  funext i
  cases i with
  | zero => simp [add,sum,delay]
  | succ i =>
    simp only [add,sum,delay]
    exact (by decide : ∀a b : Bool,((a ^^ b) ^^ a)=b) _ _

theorem Quiet.latered {x : Ray} {k : Nat} (h : Quiet k x) (n : Nat) : Quiet k (later n x) := by
  induction n with
  | zero => rwa [show later 0 x=x by funext i;simp [later]]
  | succ n ih => rw [←delay_later];exact ih.delayed

theorem Quiet.corrected {x : Ray} {k : Nat} (h : Quiet k x) (p : Bool) :
    Quiet k (correction p x) := by
  cases p
  · exact h.latered 1
  exact (h.latered 1).added (h.latered 3)

theorem orders (k : Nat) (p : Bool) (x : Ray) :
    (Quiet k (spread p x) ↔ Quiet k x) ∧ (Quiet k (hold p x) ↔ Quiet k x) := by
  induction k generalizing x with
  | zero =>
    constructor
    · constructor
      · rintro ⟨d,h⟩
        refine ⟨d,fun i l => ?_⟩
        have a := h (scale p*i) (by cases p <;> simp [scale] <;> omega)
        cases p <;> simpa [spread,scale] using a
      rintro ⟨d,h⟩
      refine ⟨scale p*d,fun i l => ?_⟩
      rw [spread,h _ (by cases p <;> simp [scale] at * <;> omega)]
      simp
    constructor
    · rintro ⟨d,h⟩
      refine ⟨d,fun i l => ?_⟩
      have a := h (scale p*i) (by cases p <;> simp [scale] <;> omega)
      cases p <;> simpa [hold,scale] using a
    rintro ⟨d,h⟩
    exact ⟨scale p*d,fun i l => h _ (by cases p <;> simp [scale] at * <;> omega)⟩
  | succ k ih =>
    have a : Quiet (k+1) (spread p x) ↔ Quiet (k+1) x := by
      rw [Quiet,Quiet,spread_sum]
      exact (ih _).2
    refine ⟨a,?_⟩
    by_cases h : Quiet k x
    · have z := ((ih x).1.mpr h).corrected p
      rw [←a,difference,Quiet,Quiet,sum_add,recover]
      exact z.cancel
    exact iff_of_false (fun v => h ((ih x).2.mp (smaller v))) (fun u => h (smaller u))

end Rule30.DoubleRelay.Bobbin.Weave.Prefix
