import Rule30.ForwardLoomPivotVeto

/-! The strict-inequality event falls in a real post-input wait,
after every new V from the active prefix has been consumed. -/
namespace Rule30.ForwardLoom.Pivot
open Rotor.Front.Pair.Compass.Queue.Flare.Focus
open Rotor.Front.Pair.Compass.Queue.Flare.Focus.Path (state reaches)
open Rotor.Front.Pair.Compass.Queue (launch limit body)
open Spark.Source (program tape cfg pass atStep)

def through (n i : Nat) := size n+2*count n i

variable (n : Nat) {s : Bits} {i j : Nat}

theorem rewritten (h : valid n i s) (l : i≤n) (b : j≤i) :
    through n i+(state program (input n i j s) (through n i)).tape.length<index n := by
  let m := boundary n j
  let r := widthV n i j
  have a := le n l
  have d := le n (Nat.le_trans b l)
  have f := pos n
  have t : through n i=span n i+2*(m+r) := by
    unfold through span size count m r widthV boundary level
    omega
  rw [t,rest n h l b]
  change span n i+2*(m+r)+(atStep (cfg 0 (tape m r)) (2*(m+r))).tape.length<index n
  rw [Spark.Source.pass]
  change span n i+2*(m+r)+(tape (Spark.Source.count 0 true m)
    (Spark.Source.count (0+m) false r)).length<index n
  rw [Spark.Source.length]
  simp only [Spark.Source.count,Spark.Source.extra,ite_true,Bool.false_eq_true,ite_false]
  unfold span count index m r widthV boundary level
  omega

theorem lower (h : valid n i s) (l : i≤n) (b : j<i) :
    Path.elapsed program (input n i j s) (through n i)<age n i (pre s) := by
  let d := through n i
  let v := (state program (input n i j s) d).tape
  have t : d+v.length<index n := rewritten n h l (Nat.le_of_lt b)
  have a : launch (3*d) v≤2^(3*index n-1) := by
    apply Nat.le_trans (Rotor.Front.Pair.Compass.Queue.range _ _).2
    exact Nat.pow_le_pow_right (by decide) (by unfold limit;omega)
  have g : launch 0 (full n i s)≤2^(3*index n-1) := by
    apply Nat.le_trans (Rotor.Front.Pair.Compass.Queue.range _ _).2
    apply Nat.pow_le_pow_right (by decide)
    rw [limit,full,lengthIn n h l l]
    have := margin n;omega
  have e : launch 0 (input n i j s)+Path.elapsed program (input n i j s) d=
      launch (3*d) v := (reaches (p:=program) (w:=input n i j s) (k:=d)
        (fun k _ => permanent n h l b k)).2
  have f := legal n h l
  rw [Rotor.Front.Pair.Compass.Queue.vacant,show 3*index n=3*index n-1+1 by omega,
    Nat.pow_succ] at f
  have x := (Rotor.Front.Pair.Compass.Queue.range 0 (input n i j s)).1
  change Path.elapsed _ _ d<_
  omega

theorem upper (h : valid n i s) (l : i≤n) (b : j<i) :
    age n i (pre s)<Path.elapsed program (input n i j s) (index n) := by
  have g := (reaches (earlier n h l (Nat.le_of_lt b))).2
  have a := permanent n h l b (index n)
  have c : launch 0 (input n i j s)≤2^(3*index n) := by
    apply Nat.le_trans (Rotor.Front.Pair.Compass.Queue.range 0 _).2
    apply Nat.pow_le_pow_right (by decide)
    rw [limit,lengthIn n h l (Nat.le_trans (Nat.le_of_lt b) l)]
    have := margin n;omega
  have d := legal n h l
  rw [Rotor.Front.Pair.Compass.Queue.vacant] at d
  cases e : (state program (input n i j s) (index n)).tape with
  | nil => exact False.elim (a e)
  | cons k w =>
    rw [e,Rotor.Front.Pair.Compass.Queue.formula (3*index n) (k::w),body] at g
    have p := Nat.mul_le_mul_left (2^(3*index n)) (show 2≤4+2*k.toNat+8*body w+1 by omega)
    have z := (Rotor.Front.Pair.Compass.Queue.range 0 (full n i s)).1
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

theorem crossing (h : valid n i s) (l : i≤n) (b : j<i) :
    ∃d,size n+2*count n i≤d ∧ d<index n ∧ stamp n i j s d<ticks n i (pre s) ∧
      ticks n i (pre s)<stamp n i j s (d+1) := by
  have z : through n i≤index n := by have := rewritten n h l (Nat.le_of_lt b);omega
  have q (d : Nat) (_ : d≤index n) :
      Path.elapsed program (input n i j s) d≠age n i (pre s) := by
    intro e
    have a := launched n (s:=s) (i:=i) (j:=j) (d:=d) (fun k _ => permanent n h l b k)
    dsimp only at a
    rw [e] at a
    exact Bool.false_ne_true ((unaligned n h l b d _).symm.trans a)
  obtain ⟨d,a,c,p,r⟩ := bracket _ (lower n h l b) (upper n h l b) z q
  exact ⟨d,a,c,Nat.mul_lt_mul_of_pos_left p (positive n),Nat.mul_lt_mul_of_pos_left r (positive n)⟩

end Rule30.ForwardLoom.Pivot
