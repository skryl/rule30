import Rule30.FourSpacing

/-!
Read four successive decrements on five full rows. For each fixed
register width, all five dates are independent of every input digit.
-/
namespace Rule30.Four
open Diamond (Digits number)
open Diagonal.Packets.Ground (right)

def array (d : Digits) := seed (d 0) (d 1) (sparse (drop d 2))

def ray : Nat → Int
  | 0 => 24
  | 1 => -125
  | k+2 => addr (slot k)

theorem initial (d : Digits) (i : Nat) : array d (ray i)=d i := by
  have z := original (d 0) (d 1) (sparse (drop d 2))
  match i with
  | 0 => exact (z 0).1
  | 1 => exact (z 0).2.1
  | k+2 =>
    rw [array,ray,(z (slot k)).2.2,found,drop,Nat.add_comm]

theorem finite_array (d : Digits) (n : Nat) (h : ∀ i≥n+2,d i=false) :
    (∀ j<edge (slot n),array d j=left j) ∧ (∀ j≥80,array d j=false) := by
  refine ⟨?_,blank _ _ _⟩
  apply fixed
  intro k hk
  apply filler
  intro i hi
  have g : n≤i := by
    by_cases a : i<n
    · have := growing a;omega
    omega
  rw [drop,h _ (by omega)]

def sample (r : Row) (t : Nat) : Digits := fun i => right r t (ray i)

theorem simultaneous (d : Digits) (n m j i : Nat) (h : j≤4) (hi : i≤n+2) :
    sample (array d) (epoch n m+date j) i=sub d j i := by
  have e := sync (d 0) (d 1) (sparse (drop d 2)) m (Nat.zero_le n) (date j)
  have a := low_digits d (sparse (drop d 2)) j h
  match i with
  | 0 =>
    have z := e 24 (by decide)
    rw [show clock (slot 0)=0 by rfl,Nat.zero_add] at z
    exact z.trans a.1
  | 1 =>
    have z := e (-125) (by decide)
    rw [show clock (slot 0)=0 by rfl,Nat.zero_add] at z
    exact z.trans a.2
  | k+2 =>
    rw [sample,array,ray,sync _ _ _ m (show k≤n by omega) _ _ (Int.le_refl _),
      high _ _ _ _ _ h,found,encoded,show k+2=2+k by omega,high_bit _ _ _ _ h,value]
    rfl

theorem rows (d : Digits) (n m j : Nat) (h : j≤4) :
    number (sample (array d) (epoch n m+date j)) (n+2)+j=
      number d (n+2)+(if number d (n+2)<j then 2^(n+2) else 0) := by
  have a : number (sample (array d) (epoch n m+date j)) (n+2)=number (sub d j) (n+2) :=
    Diamond.number_congr (fun _ hi => simultaneous d n m j _ h (Nat.le_of_lt hi))
  rw [a]
  exact (crossing d _ j (Nat.le_trans h
    (Nat.pow_le_pow_right (by decide : 0<2) (show 2≤n+2 by omega)))).1

theorem next_row (d : Digits) (n m j : Nat) (h : j<4) :
    let r := array d
    let x := sample r (epoch n m+date j)
    let y := sample r (epoch n m+date (j+1))
    number y (n+2)+1=number x (n+2)+(if number x (n+2)=0 then 2^(n+2) else 0) := by
  intro r x y
  have a : number x (n+2)=number (sub d j) (n+2) :=
    Diamond.number_congr (fun _ hi => simultaneous d n m j _ (by omega) (Nat.le_of_lt hi))
  have b : number y (n+2)=number (sub d (j+1)) (n+2) :=
    Diamond.number_congr (fun _ hi => simultaneous d n m (j+1) _ h (Nat.le_of_lt hi))
  rw [a,b,sub]
  have z := (crossing (sub d j) (n+2) 1 (Nat.two_pow_pos _)).1
  simpa only [sub,Nat.lt_one_iff] using z

end Rule30.Four
