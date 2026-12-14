import Rule30.TransitPostRipple
import Rule30.StripBits

/-!
A delayed command subtracts zero or one from a word of arbitrary
width. At each addressed crossing the updated digit and a reference
are literal cells. Equality detects the first old one bit. The high
part above that address uses the reversible encoding at the tick of
the detection. No part of the output reader takes the original word,
the payload or the suffix as input.
-/
namespace Rule30.Transit.Post.Ripple
open Ruler (frame)
open Arithmetic (Tape Agree)
open Signal (Reaches scan index delay)
open Odometer (first)
open StripBits (number)

def digit (n : Nat) (z : Row) (j : Nat) :=
  frame z (n+delay (ray j)) (ray j)

def flag (n : Nat) (z : Row) (j : Nat) :=
  digit n z j == scan (frame z n) (index (ray j)) 17

def read (n : Nat) (z : Row) (m : Nat) : Tape :=
  let i := first (flag n z) m
  fun j => if j≤i then digit n z j else
    decodeRest n i (fun u => frame z (n+delay (ray i)) (ray u)) j

variable {n m i j : Nat} {w : Tape}

theorem reaches (le : 2≤n) (w : Tape) (low : ∀ r, r<j → w r=false)
    (hi : j≤m) (b : Bool) (x : Row) :
    Reaches (start n (input n w m) b x) (ray j) := by
  have u := below j
  refine ⟨by omega,fun k l a => ?_⟩
  rw [memory le _ _ _ _ a]
  split
  next h =>
    have c : Clear j n (input n w m) :=
      fun r t => (decode.reads (idle.digital n) w m r (by omega)).trans (low r t)
    exact cleared c k l h
  rfl

theorem before_hit (le : 4≤n) (even : n%2=0) (w : Tape) (hi : j<m)
    (low : ∀ r, r<j → w r=false) (b : Bool) (x : Row) :
    let z := send n (input n w m) b x
    digit n z j=(w j ^^ b) ∧ flag n z j=w j := by
  let z := send n (input n w m) b x
  have r := reaches (by omega : 2≤n) w low (Nat.le_of_lt hi) b x
  have p := code le even (input n w m) b x
  have e : digit n z j=(w j ^^ b) := by
    have a := p.cross r
    have u := below j
    rw [memory (by omega : 2≤n) _ _ _ _ (by omega),if_pos u] at a
    rw [digit,Ruler.add]
    exact a.trans (congrArg (· ^^ b) (decode.reads (idle.digital n) w m j hi))
  refine ⟨e,?_⟩
  have f : scan (frame z n) (index (ray j)) 17= !b :=
    (p.subtract (Signal.reaches r).1).2.2
  rw [flag,e,f]
  cases w j <;> cases b <;> decide

theorem detects (le : 4≤n) (even : n%2=0) (w : Tape) (m : Nat) (b : Bool) (x : Row) :
    first (flag n (send n (input n w m) b x)) m=first w m := by
  let z := send n (input n w m) b x
  let u := flag n z
  obtain ⟨l,c,last⟩ := Odometer.first_spec w m
  obtain ⟨a,d,endbit⟩ := Odometer.first_spec u m
  rcases Nat.lt_trichotomy (first u m) (first w m) with lt|eq|lt
  · have f : u (first u m)=false :=
      (before_hit le even w (by omega : first u m<m) (fun j h => c _ (by omega)) b x).2.trans
        (c _ lt)
    have := endbit f
    omega
  · exact eq
  have f : w (first w m)=false :=
    (before_hit le even w (by omega : first w m<m) c b x).2.symm.trans (d _ lt)
  have := last f
  omega

theorem bits (le : 4≤n) (even : n%2=0) (w : Tape) (m : Nat) (b : Bool) (x : Row) :
    let z := send n (input n w m) b x
    ∀ j, j<m → read n z m j=(w j ^^ (b && decide (j≤first w m))) := by
  obtain ⟨l,c,last⟩ := Odometer.first_spec w m
  dsimp only
  intro j hi
  rw [read,detects le even]
  by_cases u : j≤first w m
  · simp only [if_pos u,decide_eq_true u,Bool.and_true]
    exact (before_hit le even w hi (fun i h => c i (by omega)) b x).1
  have h : Set w (first w m) := ⟨c,by
    cases e : w (first w m)
    · have := last e;omega
    rfl⟩
  simp only [if_neg u,decide_eq_false u,Bool.and_false,Bool.xor_false]
  exact restored (by omega : 2≤n) h (by omega : first w m<m) b x j hi

private theorem all_low {v : Tape} (b : Bool) (u : ∀ j, j<i → w j=false)
    (t : ∀ j, j<i → v j=b) :
    number w i=0 ∧ number v i+b.toNat=2^i*b.toNat := by
  induction i with
  | zero => simp [number]
  | succ i ih =>
    obtain ⟨a,d⟩ := ih (fun j h => u _ (by omega)) (fun j h => t _ (by omega))
    rw [number,number,u _ (by omega),t _ (by omega),Nat.pow_succ]
    cases b <;> simp [a,Bool.toNat] at * <;> omega

theorem arithmetic {v : Tape} {b : Bool}
    (f : ∀ j, j<m → v j=(w j ^^ (b && decide (j≤first w m)))) :
    (number v m+b.toNat)%2^m=number w m := by
  obtain ⟨l,c,last⟩ := Odometer.first_spec w m
  have low (j : Nat) (u : j<first w m) : v j=b := by
    have e : w j=false := c _ u
    rw [f _ (by omega),e,decide_eq_true (by omega : j≤first w m)]
    simp
  obtain ⟨a,d⟩ := all_low (w:=w) b c low
  rcases Nat.eq_or_lt_of_le l with e|lt
  · rw [e] at a d
    rw [a,d,Nat.mul_mod_right]
  have hit : w (first w m)=true := by
    cases z : w (first w m)
    · have := last z;omega
    rfl
  have eq (u : Nat) (p : first w m<u) (h : u≤m) :
      number v u+b.toNat=number w u := by
    induction u with
    | zero => omega
    | succ u ih =>
      rw [number,number,f _ (by omega)]
      by_cases g : u=first w m
      · subst u
        rw [decide_eq_true (Nat.le_refl _),hit,a]
        cases b <;> simp [Bool.toNat] at * <;> omega
      have z := ih (by omega) (by omega)
      rw [decide_eq_false (by omega : ¬u≤first w m)]
      cases w u <;> simp <;> omega
  rw [eq _ lt (Nat.le_refl _),Nat.mod_eq_of_lt (StripBits.small ..)]

theorem subtract (le : 4≤n) (even : n%2=0) (w : Tape) (m : Nat) (b : Bool) (x : Row) :
    let z := send n (input n w m) b x
    (number (read n z m) m+b.toNat)%2^m=number w m :=
  arithmetic (bits le even w m b x)

end Rule30.Transit.Post.Ripple
