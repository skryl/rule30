import Rule30.QuickStopFreeTraceStrip
import Rule30.Cascade

/-! A repeated two-column pattern cannot extend arbitrarily far
from the clock. The obstruction only needs a finite number of
comparisons with the proposed temporal period. -/
namespace Rule30.Quick.Stop.Free.Trace

variable {x : Row} {i j s t n p : Nat}

def encode (x : Row) (s i : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => 3*encode x s i n + digit (run x (s+n)) ↑i

theorem bound (x : Row) (s i n : Nat) : encode x s i n<3^n := by
  induction n with
  | zero => simp [encode]
  | succ n ih =>
    have := digit_lt (run x (s+n)) ↑i
    rw [encode,Nat.pow_succ]
    omega

theorem decode (e : encode x s i n=encode x t j n) : Same x x s t ↑i ↑j n := by
  induction n with
  | zero => exact fun _ l => by omega
  | succ n ih =>
    rw [encode,encode] at e
    have a := digit_lt (run x (s+n)) ↑i
    have b := digit_lt (run x (t+n)) ↑j
    intro k l
    by_cases u : k=n
    · subst k;omega
    exact ih (by omega) _ (by omega)

theorem copy (l : 0<p) (g : Same x x s (s+p) ↑i ↑i n)
    (h : Same x x t (t+p) ↑j ↑j n)
    (e : Same x x s t ↑i ↑j p) : Same x x s t ↑i ↑j n := by
  intro k m
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases a : k<p
    · exact e k a
    have b := g (k-p) (by omega)
    have c := h (k-p) (by omega)
    rw [show s+p+(k-p)=s+k by omega] at b
    rw [show t+p+(k-p)=t+k by omega] at c
    exact b.symm.trans ((ih (k-p) (by omega) (by omega)).trans c)

theorem short (a : Armed x) (h : Same x x t (t+p) ↑j ↑j (15+j)) : p%11=0 := by
  have e := (identify a a h (by omega) (by omega)).2
  omega

theorem count (a : Armed x) (l : 0<p) (h : Same x x t (t+p) ↑j ↑j (25+2*j)) :
    11*(j+1)≤3^p := by
  have g (i : Nat) (u : i≤j) (s : Nat) (m : s<11) :
      Same x x (t+s) (t+s+p) ↑i ↑i (15+j) := by
    have q : Same x x t (t+p) ↑j ↑j (25+j+(j-i)) := fun r w => h r (by omega)
    have b := q.west (j-i)
    rw [show (j:Int)-↑(j-i:Nat)=↑i by omega] at b
    intro r w
    rw [show t+s+p+r=t+p+(s+r) by omega,Nat.add_assoc]
    exact b _ (by omega)
  apply Nat.le_of_not_gt
  intro m
  let f (k : Nat) := encode x (t+k%11) (k/11) p
  obtain ⟨u,v,b,c,e⟩ := Cascade.duplicate (3^p) f (fun _ => bound _ _ _ _)
  have y := copy l (g (u/11) (by omega) (u%11) (by omega))
    (g (v/11) (by omega) (v%11) (by omega)) (decode e)
  obtain ⟨w,z⟩ := identify a a y (by omega) (by omega)
  omega

theorem finite (a : Armed x) (l : 0<p) (g : 3^p<11*(j+1)) (t : Nat) :
    ∃ r,r<25+2*j ∧ digit (run x (t+r)) ↑j≠digit (run x (t+r+p)) ↑j := by
  apply Classical.byContradiction
  intro v
  apply Nat.not_lt_of_le (count a l (t:=t) (j:=j) ?_) g
  intro r m
  rw [show t+p+r=t+r+p by omega]
  exact Classical.byContradiction (fun b => v ⟨_,m,b⟩)

theorem unbounded (a : Armed x) (l : 0<p) :
    ¬∀ j : Nat, ∃ t, ∀ s,t≤s → run x s ↑j=run x (s+p) ↑j := by
  intro h
  let j := 3^p
  obtain ⟨u,g⟩ := h j
  obtain ⟨v,q⟩ := h (j+1)
  obtain ⟨r,_,m⟩ := finite a l (j:=j) (by unfold j;omega) (u+v)
  apply m
  unfold digit
  rw [g _ (by omega),show (j:Int)+1=↑(j+1:Nat) by omega,q _ (by omega)]

def Steady (x : Row) (j t p n : Nat) :=
  ∀ r<n,run x (t+r) ↑j=run x (t+r+p) ↑j

private theorem multiply {q : Nat} (g : Steady x j t p (n+p*q)) :
    Steady x j t (p*q) n := by
  intro r w
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ] at g ⊢
    rw [ih (fun i h => g i (by omega)),←Nat.add_assoc]
    have z := g (r+p*q) (by omega)
    rw [←Nat.add_assoc] at z
    exact z

theorem two (a : Armed x) {q : Nat} (l : 0<p) (m : 0<q)
    (u : Steady x j t p (25+2*j+p*q))
    (v : Steady x (j+1) t q (25+2*j+p*q)) : 11*(j+1)≤3^(p*q) := by
  have h := multiply u
  rw [Nat.mul_comm p q] at v
  have g := multiply v
  rw [Nat.mul_comm q p] at g
  apply count a (Nat.mul_pos l m) (t:=t)
  intro r s
  rw [digit,digit,show (j:Int)+1=↑(j+1:Nat) by omega,
    show t+p*q+r=t+r+p*q by omega,h _ s,g _ s]

def Small (x : Row) (j t b : Nat) :=
  ∃ p,0<p ∧ p≤b ∧ Steady x j t p (25+2*j+b*b)

theorem adjacent (a : Armed x) {b : Nat} (g : 3^(b*b)<11*(j+1)) (t : Nat) :
    ¬(Small x j t b ∧ Small x (j+1) t b) := by
  rintro ⟨⟨p,l,u,v⟩,⟨q,m,h,w⟩⟩
  have z := Nat.mul_le_mul u h
  have d := two a l m (j:=j) (t:=t)
    (fun r e => v r (by omega)) (fun r e => w r (by omega))
  exact Nat.not_lt_of_le (Nat.le_trans d (Nat.pow_le_pow_right (by decide) z)) g

end Rule30.Quick.Stop.Free.Trace
