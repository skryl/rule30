import Rule30.DoubleLiveRouteRead
import Rule30.TwoMachine

/-!
A fixed dyadic scale and copies of the original unary input. At
capacity m, each pass contains m+1 comparisons. The reference
train contains a single bead per pass, at positions 1,2,4,8,…
The data train repeats exactly the same two interleaved unary words
in every pass. There is no computation of successive quotients or
test of the input in the reference train.
-/
namespace Rule30.Two.Halve
open Double.Live

def width (m : Nat) := m+1

def size (m : Nat) := 2*(width m*(m.log2+1))

def point (m k j : Nat) := width m*k+j

def tick (m k j : Nat) := 128*point m k j

def ruler (m : Nat) : Train := fun t =>
  let a := t/2
  decide (t%2=0 ∧ a/width m≤m.log2 ∧ a%width m=2^(a/width m))

def data (m n : Nat) : Train := fun t =>
  let a := t/2
  decide (a/width m≤m.log2 ∧ a%width m+t%2≤n)

variable {m n i j k l : Nat} {z : Row}

theorem ruler_at (m k j : Nat) (a : j≤m) :
    ruler m (2*point m k j)=decide (k≤m.log2 ∧ j=2^k) ∧
    ruler m (2*point m k j+1)=false := by
  have d : point m k j/width m=k := by
    rw [point,Nat.mul_add_div (show 0<width m by unfold width;omega),
      Nat.div_eq_of_lt (show j<width m by unfold width;omega),Nat.add_zero]
  have e : point m k j%width m=j := by
    rw [point,Nat.mul_add_mod,Nat.mod_eq_of_lt (show j<width m by unfold width;omega)]
  simp [ruler,d,e,show 2*point m k j/2=point m k j by omega]

theorem data_at (m n k j : Nat) (a : j≤m) (b : k≤m.log2) :
    data m n (2*point m k j)=decide (j≤n) ∧
    data m n (2*point m k j+1)=decide (j<n) := by
  have d : point m k j/width m=k := by
    rw [point,Nat.mul_add_div (show 0<width m by unfold width;omega),
      Nat.div_eq_of_lt (show j<width m by unfold width;omega),Nat.add_zero]
  have e : point m k j%width m=j := by
    rw [point,Nat.mul_add_mod,Nat.mod_eq_of_lt (show j<width m by unfold width;omega)]
  simp [data,show 2*point m k j/2=point m k j by omega,
    show (2*point m k j+1)/2=point m k j by omega,d,e,b]
  omega

theorem ends (m n : Nat) : Ends (ruler m) (size m) ∧ Ends (data m n) (size m) := by
  have late (t : Nat) (a : size m≤t) : ¬t/2/width m≤m.log2 := by
    have b := Nat.le_div_iff_mul_le (show 0<width m by unfold width;omega)
      |>.mpr (show (m.log2+1)*width m≤t/2 by rw [Nat.mul_comm];unfold size at a;omega)
    omega
  exact ⟨fun t l => by simp [ruler,late t l],fun t l => by simp [data,late t l]⟩

def board (m n w : Nat) : Job :=
  ⟨ruler m,data m n,size m,w,(ends m n).1,(ends m n).2⟩

def Ready (m n : Nat) (z : Row) := Fits z (ruler m) (data m n)

def alarm := detector false

theorem event (h : Ready m n z) (b : n≤m) (t : Nat) :
    alarm.fires (run z t) ↔ ∃ k, n=2^k ∧ t=tick m k n+59 := by
  rw [alarm,Fits.event h]
  constructor
  · rintro ⟨s,rfl,e,f,_,g⟩
    have even : s%2=0 := (of_decide_eq_true e).1
    obtain ⟨k,j,a,rfl⟩ : ∃ k j, j≤m ∧ s=2*point m k j := by
      refine ⟨s/2/width m,s/2%width m,?_,?_⟩
      · exact Nat.le_of_lt_succ (Nat.mod_lt _ (show 0<width m by unfold width;omega))
      rw [point,Nat.div_add_mod];omega
    rw [(ruler_at _ _ _ a).1,decide_eq_true_eq] at e
    rw [(data_at _ _ _ _ a e.1).1,decide_eq_true_eq] at f
    rw [(data_at _ _ _ _ a e.1).2,decide_eq_false_iff_not] at g
    have y : j=n := by omega
    subst j
    exact ⟨k,e.2,by unfold tick;omega⟩
  rintro ⟨k,e,rfl⟩
  have l := (Nat.le_log2 (show m≠0 by have := Nat.pow_pos (n:=k) (by decide : 0<2);omega)).mpr
    (show 2^k≤m by omega)
  refine ⟨2*point m k n,by unfold tick;omega,?_,?_,(ruler_at _ _ _ b).2,?_⟩
  · rw [(ruler_at _ _ _ b).1];exact decide_eq_true ⟨l,e⟩
  · rw [(data_at _ _ _ _ b l).1];exact decide_eq_true (Nat.le_refl _)
  rw [(data_at _ _ _ _ b l).2];exact decide_eq_false (Nat.lt_irrefl _)

def positive (x : Row) := x (-123) ^^ x (-57)

theorem read (h : Ready m n z) (b : n≤m) (a : j≤n) (l : k≤m.log2) :
    positive (run z (tick m k j))=decide (j<n) := by
  have y := Route.raw (Fits.after h (2*point m k j))
  have s : tick m k j=64*(2*point m k j) := by unfold tick;omega
  obtain ⟨d,e⟩ := data_at m n k j (by omega) l
  rw [positive,s,y.1,y.2.2.2.1]
  simp only [drop,Nat.add_zero,d,e,(ruler_at m k j (by omega)).2,Bool.and_false,
    Bool.or_false,Bool.xor_assoc,Bool.xor_self,Bool.xor_false]

theorem before (m : Nat) (p : i≤m) (q : k<l) (j : Nat) :
    tick m k i+127<tick m l j := by
  have a := Nat.mul_le_mul_left (width m) q
  rw [Nat.mul_succ] at a
  unfold tick point
  unfold width at *
  omega

end Rule30.Two.Halve
