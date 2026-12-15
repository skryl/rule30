import Rule30.TwoHalveInput

/-!
A capacity-dependent dyadic ruler and one raw unary word repeated
unchanged. Each pass may transfer pairs at either of two rates.
Neither train depends on those choices or on the finite controller.
The stretch makes room for every possible sequence of rate changes.
-/
namespace Rule30.Two.Scale
open Double.Live

/-- A fast pair credits 2p+1 units. A slow pair credits one. -/
def base (p : Nat) := 2*p+1

def stretch (p m : Nat) := base p^(m.log2+1)
def size (p m n : Nat) := stretch p m*n
def cap (p m : Nat) := size p m m

theorem base_pos (p : Nat) : 0<base p := by unfold base;omega
theorem long (p m : Nat) : 0<stretch p m := Nat.pow_pos (base_pos _)
theorem fits (p : Nat) {m n : Nat} (b : n≤m) : size p m n≤cap p m :=
  Nat.mul_le_mul_left _ b

theorem room (p m : Nat) : m≤cap p m := Nat.le_mul_of_pos_left _ (long _ _)

theorem logs (p m : Nat) : m.log2≤(cap p m).log2 := by
  by_cases e : m=0
  · subst m;simp
  have h := room p m
  exact (Nat.le_log2 (show cap p m≠0 by omega)).mpr
    (Nat.le_trans ((Nat.le_log2 e).mp (Nat.le_refl _)) h)

/-- Only the dyadic ruler contains this periodic pattern. Its argument
is a grid address, independent of the unary input. -/
def Val (n k : Nat) := n%2^k=0 ∧ n/2^k%2=1
instance (n k : Nat) : Decidable (Val n k) := by unfold Val;infer_instance

variable {p m n k l d j : Nat} {z : Row}

theorem val_mul (k d : Nat) : Val (2^k*d) k ↔ d%2=1 := by
  simp [Val,Nat.mul_mod_right,Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide : 0<2))]

theorem Val.split (a : Val n k) : ∃ d, n=2^k*d ∧ d%2=1 := by
  have e := Nat.div_add_mod n (2^k)
  rw [a.1,Nat.add_zero] at e
  exact ⟨_,e.symm,a.2⟩

theorem Val.limit (a : Val n k) (b : n≤m) : k≤m.log2 := by
  obtain ⟨d,rfl,g⟩ := a.split
  have e := Nat.le_trans (Nat.le_mul_of_pos_right (2^k) (show d>0 by omega)) b
  have u : 0<2^k := Nat.pow_pos (by decide)
  exact (Nat.le_log2 (by omega : m≠0)).mpr e

theorem Val.not_lower (a : Val n k) (f : n=2^l*d) : l≤k := by
  by_cases h : l≤k
  · exact h
  obtain ⟨r,rfl⟩ : ∃ r, l=k+(r+1) := ⟨l-k-1,by omega⟩
  rw [Nat.pow_add,Nat.mul_assoc] at f
  rw [f,val_mul,Nat.pow_succ,Nat.mul_comm (2^r) 2,Nat.mul_assoc] at a
  omega

theorem Val.unique (a : Val n k) (b : Val n l) : k=l := by
  obtain ⟨_,h,_⟩ := a.split
  obtain ⟨_,g,_⟩ := b.split
  exact Nat.le_antisymm (b.not_lower h) (a.not_lower g)

def ruler (p m : Nat) : Train := fun t =>
  let a := t/2
  let k := a/Halve.width (cap p m)
  let j := a%Halve.width (cap p m)
  decide (t%2=0 ∧ k≤(cap p m).log2 ∧ k%2=0 ∧ Val (j/stretch p m) k)

def Ready (p m n : Nat) (z : Row) :=
  Fits z (ruler p m) (Halve.data (cap p m) (size p m n))

theorem ruler_at (p m k j : Nat) (a : j≤cap p m) :
    ruler p m (2*Halve.point (cap p m) k j)=
      decide (k≤(cap p m).log2 ∧ k%2=0 ∧ Val (j/stretch p m) k) ∧
    ruler p m (2*Halve.point (cap p m) k j+1)=false := by
  let M := cap p m
  have f : Halve.point M k j/Halve.width M=k := by
    rw [Halve.point,Nat.mul_add_div (show 0<Halve.width M by unfold Halve.width;omega),
      Nat.div_eq_of_lt (show j<Halve.width M by unfold Halve.width M;omega),Nat.add_zero]
  have e : Halve.point M k j%Halve.width M=j := by
    rw [Halve.point,Nat.mul_add_mod,Nat.mod_eq_of_lt (show j<Halve.width M by
      unfold Halve.width M;omega)]
  unfold M at *
  simp [ruler,f,e,show 2*Halve.point (cap p m) k j/2=Halve.point (cap p m) k j by omega]

def board (p m n w : Nat) : Job where
  b := ruler p m
  c := Halve.data (cap p m) (size p m n)
  bound := Halve.size (cap p m)
  word := w
  stopB t a := by
    let M := cap p m
    have l : ¬t/2/Halve.width M≤M.log2 := by
      have u := (Nat.le_div_iff_mul_le (show 0<Halve.width M by unfold Halve.width;omega))
        |>.mpr (show (M.log2+1)*Halve.width M≤t/2 by
          rw [Nat.mul_comm];unfold Halve.size at a;unfold M;omega)
      omega
    unfold M at l
    simp [ruler,l]
  stopC := (Halve.ends _ _).2

def endTick (p m n k : Nat) := Halve.tick (cap p m) k (size p m n)

theorem Ready.event (h : Ready p m n z) (b : n≤m) (t : Nat) :
    Halve.alarm.fires (run z t) ↔
      ∃ k, Val n k ∧ k%2=0 ∧ t=endTick p m n k+59 := by
  have max := fits p b
  let M := cap p m
  rw [Halve.alarm,Fits.event h]
  constructor
  · rintro ⟨s,rfl,e,f,_,g⟩
    have even : s%2=0 := (of_decide_eq_true e).1
    obtain ⟨k,j,a,rfl⟩ : ∃ k j, j≤M ∧ s=2*Halve.point M k j := by
      refine ⟨s/2/Halve.width M,s/2%Halve.width M,?_,?_⟩
      · exact Nat.le_of_lt_succ (Nat.mod_lt _ (show 0<Halve.width M by unfold Halve.width;omega))
      rw [Halve.point,Nat.div_add_mod];omega
    unfold M at *
    rw [(ruler_at _ _ _ _ a).1,decide_eq_true_eq] at e
    obtain ⟨c,d⟩ := Halve.data_at _ (size p m n) _ _ a e.1
    rw [c,decide_eq_true_eq] at f
    rw [d,decide_eq_false_iff_not] at g
    have val := e.2.2
    rw [show j=size p m n by omega,size,Nat.mul_div_cancel_left _ (long _ _)] at val
    exact ⟨k,val,e.2.1,by unfold endTick Halve.tick;rw [show j=size p m n by omega];omega⟩
  rintro ⟨k,v,u,rfl⟩
  have l := Nat.le_trans (v.limit b) (logs p m)
  refine ⟨2*Halve.point M k (size p m n),by unfold endTick Halve.tick M;omega,?_,?_,
    (ruler_at _ _ _ _ max).2,?_⟩
  · rw [(ruler_at _ _ _ _ max).1,decide_eq_true_eq,size,Nat.mul_div_cancel_left _ (long _ _)]
    exact ⟨l,u,v⟩
  · rw [(Halve.data_at _ _ _ _ max l).1];exact decide_eq_true (Nat.le_refl _)
  rw [(Halve.data_at _ _ _ _ max l).2];exact decide_eq_false (Nat.lt_irrefl _)

theorem Ready.read (h : Ready p m n z) (b : n≤m)
    (a : j≤size p m n) (l : k≤m.log2) :
    Halve.positive (run z (Halve.tick (cap p m) k j))=decide (j<size p m n) := by
  have g := Nat.le_trans a (fits p b)
  have u := Nat.le_trans l (logs p m)
  have y := Route.raw (Fits.after h (2*Halve.point (cap p m) k j))
  have s : Halve.tick (cap p m) k j=64*(2*Halve.point (cap p m) k j) := by
    unfold Halve.tick;omega
  obtain ⟨d,e⟩ := Halve.data_at _ (size p m n) k j g u
  rw [Halve.positive,s,y.1,y.2.2.2.1]
  simp only [drop,Nat.add_zero,d,e,(ruler_at p m k j g).2,Bool.and_false,
    Bool.or_false,Bool.xor_assoc,Bool.xor_self,Bool.xor_false]

end Rule30.Two.Scale
