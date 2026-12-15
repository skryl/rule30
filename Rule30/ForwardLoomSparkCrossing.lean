import Rule30.ForwardLoomSparkVeto

/-! A negative opening is strictly inside an actual wait, after
the original input has been consumed. The two surrounding genuine
launches are both among the calibrated low cells. -/
namespace Rule30.ForwardLoom.Spark.Source
open Rotor.Front.Pair.Compass.Queue.Flare.Focus.Path (elapsed state live reaches)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open Rotor.Front.Pair.Compass.Queue (launch limit twice bounded body)
open Rotor.Front.Pair.Compass.Pulse (Word)

variable (n : Nat) {j : Nat}

private theorem short (v : Word) (h : 0<v.length) (k : Nat) :
    launch k v+2^k≤2^(k+3*v.length) := by
  have a : 2^(3*v.length)%2=0 := by
    rw [show 3*v.length=(3*v.length-1)+1 by omega,Nat.pow_succ]
    omega
  have b := bounded v
  have c := twice v
  rw [Rotor.Front.Pair.Compass.Queue.formula,Nat.pow_add,←Nat.mul_succ]
  exact Nat.mul_le_mul_left _ (by omega)

theorem rewritten (l : j≤n+1) :
    let v := (state program (input n j) (size n)).tape
    0<v.length ∧ size n+v.length≤index n := by
  let m := countU n j
  let k := countV n j
  have b : size n=2*(m+k) := by unfold m k countU countV size;omega
  change 0<(atStep (cfg 0 (tape m k)) (size n)).tape.length ∧
    size n+(atStep (cfg 0 (tape m k)) (size n)).tape.length≤index n
  rw [b,pass]
  change 0<(tape (count 0 true m) (count (0+m) false k)).length ∧
    _+(tape (count 0 true m) (count (0+m) false k)).length≤_
  rw [length]
  have h : 20*(n+1)≤index n := by rw [formula];have := popSmall (n+1);omega
  simp only [count,extra,ite_true,Bool.false_eq_true,ite_false]
  unfold m k countU countV
  omega

theorem lower (l : j≤n+1) :
    elapsed program (input n j) (size n)<age n := by
  obtain ⟨p,q⟩ := rewritten n l
  have a := short _ p (3*size n)
  have g : 2^(3*size n+3*(state program (input n j) (size n)).tape.length)≤2^(3*index n) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have z : launch 0 (full n)≤2^(3*size n) := by
    have h := (Rotor.Front.Pair.Compass.Queue.range 0 (full n)).2
    rw [limit,show (full n).length=size n from width n (Nat.le_refl _),Nat.zero_add] at h
    exact h
  have v := (Rotor.Front.Pair.Compass.Queue.range 0 (input n j)).1
  have h := (reaches (p:=program) (w:=input n j) (k:=size n)
    (fun i u => earlier n l i (by have := margin n;omega))).2
  have b := arrival n
  omega

theorem upper (l : j<n+1) :
    age n<elapsed program (input n j) (index n) := by
  have g := (reaches (earlier n (Nat.le_of_lt l))).2
  have a := permanent n l (index n)
  have b : launch 0 (input n j)≤2^(3*index n) := by
    apply Nat.le_trans (Rotor.Front.Pair.Compass.Queue.range 0 _).2
    apply Nat.pow_le_pow_right (by decide)
    rw [limit,width n (Nat.le_of_lt l)]
    have := margin n
    omega
  have d := arrival n
  cases e : (state program (input n j) (index n)).tape with
  | nil => exact False.elim (a e)
  | cons k w =>
    rw [e,Rotor.Front.Pair.Compass.Queue.formula (3*index n) (k::w),body] at g
    have p := Nat.mul_le_mul_left (2^(3*index n)) (show 2≤4+2*k.toNat+8*body w+1 by omega)
    have h := (Rotor.Front.Pair.Compass.Queue.range 0 (full n)).1
    omega

private theorem bracket (f : Nat → Nat) {m k t : Nat} (a : f m<t) (b : t<f k)
    (l : m≤k) (e : ∀i≤k,f i≠t) : ∃i,m≤i ∧ i<k ∧ f i<t ∧ t<f (i+1) := by
  induction k with
  | zero => rw [show m=0 by omega] at a;omega
  | succ k ih =>
    have d : m≤k := by
      apply Nat.le_of_not_gt
      intro h
      rw [show m=k+1 by omega] at a;omega
    rcases Nat.lt_or_gt_of_ne (e k (by omega)) with u|u
    · exact ⟨k,d,by omega,u,b⟩
    obtain ⟨i,h,v,p,q⟩ := ih u d (fun i g => e i (by omega))
    exact ⟨i,h,by omega,p,q⟩

theorem crossing (l : j<n+1) :
    let w := input n j
    ∃i,size n≤i ∧ i<index n ∧ stamp n w i<ticks n ∧ ticks n<stamp n w (i+1) := by
  have d : size n≤index n := by have := margin n;omega
  have b (i : Nat) (u : i≤index n) : elapsed program (input n j) i≠age n := by
    intro h
    have a := launched n (w:=input n j) (i:=i) (fun k _ => permanent n l k)
    dsimp only at a
    rw [h] at a
    exact Bool.false_ne_true ((unaligned n j l i _).symm.trans a)
  obtain ⟨i,h,v,p,q⟩ := bracket _ (lower n (Nat.le_of_lt l)) (upper n l) d b
  have z : ticks n=(reader n (input n j)).P*age n := by rw [reader,period];rfl
  refine ⟨i,h,v,?_,?_⟩ <;> rw [z] <;> apply Nat.mul_lt_mul_of_pos_left
  · exact p
  · exact (reader n _).positive
  · exact q
  exact (reader n _).positive

end Rule30.ForwardLoom.Spark.Source
