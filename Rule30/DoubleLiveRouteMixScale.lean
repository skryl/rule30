import Rule30.DoubleLiveRouteMixLimit

/-!
Encode n by one common length S·n. At index r an active quantity x
occupies x units of 2·2^r·3^(2L-r) positions, where L is the bit
height of the capacity. Increasing r by one shrinks the unit by 2/3,
so the same physical length represents 3x/2 after a forward success.
The reverse choice increases the unit by 3/2.
-/
namespace Rule30.Two.Mix
open Quotient

def unit (m r : Nat) := 2*(2^r*3^(2*m.log2-r))
def stretch (m : Nat) := unit m m.log2
def size (m n : Nat) := stretch m*n
def width (m : Nat) := stretch m*(m+1)

theorem positive (m r : Nat) : 0<unit m r := Nat.mul_pos (by decide)
  (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide : 0<3)))

theorem enough (m : Nat) : 2*(2*m.log2+1)≤stretch m := by
  have aux (l : Nat) : 2*l+1≤3^l := by
    induction l with
    | zero => decide
    | succ l ih => rw [Nat.pow_succ];omega
  rw [stretch,unit,show 2*m.log2-m.log2=m.log2 by omega]
  exact Nat.mul_le_mul_left _ (Nat.le_trans (aux _)
    (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide : 0<2))))

theorem room {n m : Nat} (b : n≤m) : size m n+stretch m≤width m := by
  unfold size width
  rw [← Nat.mul_succ]
  exact Nat.mul_le_mul_left _ (by omega)

structure At (m n x r : Nat) : Prop where
  fit : n≤m
  book : ∃ c i j u v, Core c ∧ i+j≤m.log2 ∧ n=value c i j ∧
    x=value c u v ∧ u+v=i+j ∧ r+u=m.log2+i

variable {m n x r : Nat} {Q : Type} {p : Program Q}

theorem initial (b : n≤m) : At m n n m.log2 := by
  obtain ⟨c,i,j,f,e,h⟩ := split n
  exact ⟨b,c,i,j,i,j,f,Nat.le_trans h (height b),e,e,rfl,rfl⟩

theorem At.limit (w : At m n x r) : r≤2*m.log2 := by
  obtain ⟨_,_,_,_,_,_,l,_,_,_,h⟩ := w.book
  omega

theorem At.amount (w : At m n x r) : unit m r*x=size m n := by
  obtain ⟨c,i,j,u,v,_,l,d,e,g,h⟩ := w.book
  have f (s a b : Nat) :
      unit m s*value c a b=2*(2^(s+a)*3^(2*m.log2-s+b)*c) := by
    rw [unit,value,Nat.pow_add,Nat.pow_add];ac_rfl
  rw [d,e,size,stretch,f,f,h,show 2*m.log2-r+v=2*m.log2-m.log2+j by omega]

def move (r x : Nat) (v : Option (Order Q)) : Nat :=
  match v with
  | none => r
  | some u =>
    if x=0 then r
    else if u.accept x then (if u.d=1 then r+1 else r-1)
    else r

theorem At.next (w : At m n x r) (a : Mixed p) (q : Q) :
    At m n (Quotient.next p (q,x)).2 (move r x (p q)) := by
  cases h : p q with
  | none => simpa [Quotient.next,h,move] using w
  | some u =>
    by_cases z : x=0
    · subst x
      simpa [Quotient.next,h,move,Order.eval,Order.accept] using w
    cases g : u.accept x with
    | false => simpa [Quotient.next,h,move,Order.eval,g,z] using w
    | true =>
      obtain ⟨c,i,j,s,t,f,l,d,e,v,y⟩ := w.book
      have nz : c≠0 := by intro d;apply z;simp [e,d,value]
      obtain ⟨fl,fr⟩ := f.resolve_left nz
      have b : x%(u.d+1)=0 := of_decide_eq_true g
      rw [move,if_neg z,if_pos g]
      rcases a _ _ h with ⟨ld,la⟩|⟨ld,la⟩
      · cases s with
        | zero => rw [e,ld] at b;exact False.elim (left_limit fl t b)
        | succ s =>
          rw [if_pos ld,e,forward p q u h ld la]
          exact ⟨w.fit,c,i,j,s,t+1,f,l,d,rfl,by omega,by omega⟩
      cases t with
      | zero => rw [e,ld] at b;exact False.elim (right_limit fr s b)
      | succ t =>
        rw [if_neg (show u.d≠1 by omega),e,backward p q u h ld la]
        exact ⟨w.fit,c,i,j,s+1,t,f,l,d,rfl,by omega,by omega⟩

/-- The index is an observer variable. The installation does not
evaluate this recursion. -/
def index (p : Program Q) (q : Q) (m n : Nat) : Nat → Nat
  | 0 => m.log2
  | t+1 => move (index p q m n t) (state p q n t).2 (p (state p q n t).1)

theorem Mixed.indexed (a : Mixed p) (b : n≤m) (q : Q) (t : Nat) :
    At m n (state p q n t).2 (index p q m n t) := by
  induction t with
  | zero => exact initial b
  | succ t ih =>
    rw [index,state_next]
    exact ih.next a _

end Rule30.Two.Mix
