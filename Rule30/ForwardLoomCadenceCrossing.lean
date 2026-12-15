import Rule30.ForwardLoomCadenceVeto

/-! The negative contact falls strictly between two consecutive
legal launches after the full original input and all V tokens
written by the prefix have been consumed. -/
namespace Rule30.ForwardLoom.Cadence
open Rotor.Front.Pair.Compass.Queue.Flare.Focus
open Rotor.Front.Pair.Compass.Queue (launch)
open Spark.Source (program)

variable (n : Nat) {s : Flags} {j : Nat}

theorem advanced (h : valid n s) (l : j<n+1) (i : Nat) :
    (active n j s).E+Path.elapsed program (input n j s) (span n+i)=
      radix n*(launch 0 (Spark.Source.input n j)+Path.elapsed program (Spark.Source.input n j) i) := by
  have a : Path.live program (input n j s) (span n+i) :=
    fun k _ => permanent n h l k
  have b : Path.live program (Spark.Source.input n j) i :=
    fun k _ => Spark.Source.permanent n l k
  rw [atAge n h a,rest n h (Nat.le_of_lt l),(Path.reaches b).2,
    Rotor.Front.Pair.Compass.Queue.formula,Rotor.Front.Pair.Compass.Queue.formula,
    Nat.mul_add 3 (span n) i,Nat.pow_add,Nat.mul_assoc,radix]

theorem observed (h : valid n s) (l : j≤n+1) :
    (active n j s).E+age n (pad s)=
      radix n*(launch 0 (Spark.Source.input n j)+Spark.Source.age n) := by
  rw [initialAge n h,input,←start n (width h),Nat.add_assoc,finish n (width h),divisible n l]

theorem crossing (h : valid n s) (l : j<n+1) :
    ∃i,size n+2*(n+1)≤i ∧ i<index n ∧ stamp n j s i<ticks n (pad s) ∧
      ticks n (pad s)<stamp n j s (i+1) := by
  obtain ⟨i,g,z,p,q⟩ := Spark.Source.crossing n l
  rw [Spark.Source.stamp,Spark.Source.reader,Spark.Source.period,Spark.Source.ticks] at p q
  have b := Nat.lt_of_mul_lt_mul_left p
  have c := Nat.lt_of_mul_lt_mul_left q
  have a := observed n h (Nat.le_of_lt l)
  have pos : 0<radix n := Nat.two_pow_pos _
  refine ⟨span n+i,by unfold Spark.Source.size at g;unfold size span;omega,
    by unfold index;omega,?_,?_⟩
  · apply Nat.mul_lt_mul_of_pos_left _ (positive n)
    apply Nat.lt_of_add_lt_add_left (n:=(active n j s).E)
    rw [a,advanced n h l]
    exact Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_left b _) pos
  rw [Nat.add_assoc]
  apply Nat.mul_lt_mul_of_pos_left _ (positive n)
  apply Nat.lt_of_add_lt_add_left (n:=(active n j s).E)
  rw [a,advanced n h l]
  exact Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_left c _) pos

end Rule30.ForwardLoom.Cadence
