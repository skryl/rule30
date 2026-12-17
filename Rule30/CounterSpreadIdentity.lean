import Rule30.CounterSpreadCompare

/-!
One control stream identifies the entire earlier physical state,
including the location of the digit relative to the left edge.
-/
namespace Rule30.CounterSpread
open Carrier Clock

variable {x y : Row} {t p j k : Nat}

theorem earlier (h : Tap x p j) (g : Tap y p k)
    (u : (j-1)*p≤t) (v : (k-1)*p≤t)
    (e : ∀ w : Nat, t≤w → drive x j w=drive y k w) (d : Nat) :
    ∀ w : Nat, t≤w →
      ray x w (j-2-↑d:Int)=ray y w (k-2-↑d:Int) ∧
      ray x w (j-1-↑d:Int)=ray y w (k-1-↑d:Int) := by
  induction d with
  | zero =>
    intro w hw
    simp only [Int.natCast_zero,Int.sub_zero]
    exact ⟨e w hw,(h.guard (by omega)).trans (g.guard (by omega)).symm⟩
  | succ d ih =>
    intro w hw
    obtain ⟨a,b⟩ := ih w hw
    have c := (ih (w+1) (by omega)).2
    rw [advance,advance,localRule,localRule,
      show (j:Int)-1-↑d-1=j-2-↑d by omega,show (k:Int)-1-↑d-1=k-2-↑d by omega,
      a,b,Bool.xor_left_inj] at c
    rw [show (j:Int)-2-↑(d+1:Nat)=j-1-↑d-2 by omega,
      show (k:Int)-2-↑(d+1:Nat)=k-1-↑d-2 by omega,
      show (j:Int)-1-↑(d+1:Nat)=j-2-↑d by omega,
      show (k:Int)-1-↑(d+1:Nat)=k-2-↑d by omega]
    exact ⟨c,a⟩

theorem identity (a : Root x) (b : Root y) (h : Tap x p j) (g : Tap y p k)
    (u : (j-1)*p≤t) (v : (k-1)*p≤t)
    (e : ∀ w : Nat, t≤w → drive x j w=drive y k w) :
    j=k ∧ Agree (j-1:Int) (ray x t) (ray y t) := by
  have f (d : Nat) := (earlier h g u v e d t (Nat.le_refl _)).2
  have pos := h.pos
  have pos' := g.pos
  have r : j=k := by
    rcases Nat.lt_trichotomy j k with lt | r | lt
    · have q := f (k-1)
      rw [(a.after t).blank _ (by omega),show (k:Int)-1-↑(k-1:Nat)=0 by omega,
        (b.after t).high] at q
      contradiction
    · exact r
    have q := f (j-1)
    rw [(b.after t).blank _ (by omega),show (j:Int)-1-↑(j-1:Nat)=0 by omega,
      (a.after t).high] at q
    contradiction
  refine ⟨r,?_⟩
  subst k
  intro i hi
  simpa only [show (j:Int)-1-↑((j:Int)-1-i).toNat=i by omega] using f ((j:Int)-1-i).toNat

theorem change_iff (a : Root x) (b : Root y) (h : Tap x p j) (g : Tap y p k)
    (hp : 0<p) (u : (j-1)*p≤t) (v : (k-1)*p≤t) :
    (∃ w : Nat, t≤w ∧ w<t+p ∧ Fresh x y j k w) ↔
      ¬ (j=k ∧ Agree (j-1:Int) (ray x t) (ray y t)) := by
  constructor
  · rintro ⟨w,l,_,d,f⟩ ⟨rfl,s⟩
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le l
    have z := s.after m
    rw [←Carrier.add,←Carrier.add] at z
    apply f
    rw [advance,advance,z _ (by omega),z _ (by omega),d]
  intro c
  apply Classical.byContradiction
  intro m
  exact c (identity a b h g u v
    (synchronized h g hp u v (fun w l r s => m ⟨w,l,r,s⟩)))

end Rule30.CounterSpread
