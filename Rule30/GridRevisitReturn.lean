import Rule30.GridRevisitPath

/-!
In the frame moving east by one site per tick, recurrence of an
eastern half-row extends down to any finite cut. Both rows can use
one return time. This supplies a later difference to the path proof.
-/
namespace Rule30.Grid.Revisit
open Ruler (frame)

variable {x y u v : Row} {a b : Int} {p : Nat}

def Reset (x : Row) (a : Int) (p : Nat) := ∀ i≥a, frame x p i=x i

def Shared (x y : Row) := ∃ a p, 0<p ∧ Reset x a p ∧ Reset y a p

theorem Reset.lower (h : Reset x a p) : Reset x (a-1) (p+p) := by
  intro i l
  have f : ∀ j>i,frame x p j=x j := fun j d => h _ (by omega)
  rw [Ruler.add]
  by_cases e : frame x p i=x i
  · have g : ∀ j≥i,frame x p j=x j := by
      intro j d
      by_cases b : j=i
      · rwa [b]
      exact f _ (by omega)
    exact (Ruler.same g p i (Int.le_refl _)).trans e
  have d := (Ruler.front (show Rightmost (frame x p) x i from ⟨e,f⟩) p).1
  exact (show ∀ a b c : Bool,a≠b → c≠a → c=b by decide) _ _ _ e d

theorem Reset.through (h : Reset x a p) (k : Nat) :
    Reset x (a-↑k) (p*2^k) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [Nat.pow_succ,←Nat.mul_assoc,Nat.mul_two,show a-↑(k+1:Nat)=a-↑k-1 by omega]
    exact ih.lower

theorem Reset.repeatAt (h : Reset x a p) (k t : Nat) :
    ∀ i≥a,frame x (t+p*k) i=frame x t i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,show t+(p*k+p)=p+(t+p*k) by omega,Ruler.add]
    intro i l
    exact (Ruler.same h _ i l).trans (ih _ l)

theorem Patch.shared (d : Patch x y u v a) (h : Shared x y) : Shared u v := by
  obtain ⟨j,p,l,e,f⟩ := h
  refine ⟨max j a,p,l,fun i b => ?_,fun i b => ?_⟩
  · have w : ∀ i≥a,u i=x i := fun i s => (d.east _ s).1
    exact (Ruler.same w p i (by omega)).trans ((e _ (by omega)).trans (w _ (by omega)).symm)
  have w : ∀ i≥a,v i=y i := fun i s => (d.east _ s).2
  exact (Ruler.same w p i (by omega)).trans ((f _ (by omega)).trans (w _ (by omega)).symm)

def Live (x y : Row) (a : Int) := ∃ t, frame x t a≠frame y t a

theorem Live.later (h : Live x y a) (e : Shared x y) (start : Nat) :
    ∃ t, start≤t ∧ 2≤a+↑t ∧ frame x t a≠frame y t a := by
  obtain ⟨s,g⟩ := h
  obtain ⟨j,p,l,c,d⟩ := e
  let n := (j-a).toNat
  let k := start+(2-a).toNat
  let q := p*2^n
  have lq : 0<q := Nat.mul_pos l (Nat.two_pow_pos _)
  have z : k≤q*k := Nat.le_mul_of_pos_left k lq
  refine ⟨s+q*k,by unfold k at *;omega,by unfold k at *;omega,?_⟩
  rw [show q=p*2^n from rfl,(c.through n).repeatAt k s _ (by unfold n;omega),
    (d.through n).repeatAt k s _ (by unfold n;omega)]
  exact g

theorem Live.visit (h : Live x y a) (e : Shared x y) (start : Nat) :
    ∃ u v t j, Patch x y u v a ∧ start≤t ∧ (j=2 ∨ j=3) ∧ j-↑t≤a ∧
      run u t j≠run v t j := by
  obtain ⟨k,l,r,g⟩ := h.later e (start+(3-a).toNat)
  let n := (a+↑k-2).toNat
  have q : a+↑k=2+↑n := by unfold n;omega
  rw [Ruler.frame,Ruler.frame,q] at g
  obtain ⟨u,v,t,j,d,p,_,b,z⟩ := seek n g
  rw [show 2+↑n-↑k=a by omega] at d
  exact ⟨u,v,t,j,d,by omega,b,by omega,z⟩

end Rule30.Grid.Revisit
