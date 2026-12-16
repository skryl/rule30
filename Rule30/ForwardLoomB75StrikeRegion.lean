import Rule30.ForwardLoomB75StrikeSensor

namespace Rule30.ForwardLoom.B75.Strike
open Rule30.HiddenTile
open Rule30.HiddenTile.Holly
open Rule30.HiddenTile.Holly.Home.Nine
open Rule30.Recurrent (frame)
open Rule30.HiddenTile.Fir (view)
open Rule30.Routing.Op (LeftEq)
set_option Elab.async false

/- A segment either contains the one indicated mark or pushes a
   candidate far enough forward that the next blank rules it out. -/
structure Region (x : Row) (s : Nat) (mark : Prop) : Prop where
  blank : quiet x
  shows : mark → alarm.fires (run x 959)
  only : ∀t,t<s → trace x t → (t=959 ∧ mark) ∨ s+730<t+4096

variable {x y : Row} {i : Phase} {k d p : Nat} {post : Code}
variable {r s t : Nat} {mark : Prop}

theorem stop (b : quiet (run x s)) (h : trace x t)
    (l : t≤s+700) (u : s+709<t+4096) : False := by
  obtain ⟨j,w⟩ := high (s+700-t)
  have v := h (s+700-t+j.val) (by omega)
  rw [show t+(s+700-t+j.val)=s+(700+j.val) by omega,run_add,b,w] at v
  contradiction

theorem Takes.region (g : Takes x y i k d p post)
    (b : p≤7) (a : d≤72) (e : k≤45) (z : p=7 → d=72)
    (m : mark ↔ p=7 ∧ i=0) (l : s≤length k) :
    Region x s mark := by
  refine ⟨g.blank b a,?_,?_⟩
  · intro h
    obtain ⟨rfl,rfl⟩ := m.mp h
    have := z rfl
    subst d
    exact g.emits
  intro t u h
  by_cases f : t+486<959
  · exact False.elim (stop (s:=0) (g.blank b a) h (by omega) (by omega))
  by_cases q : 959+(length k-3600)<t+587
  · exact .inr (by unfold length at *;omega)
  let v := t+486-959
  have c := h 486 (by decide)
  have w := h 587 (by decide)
  rw [show beat 0 486=false by decide,show t+486=959+v by unfold v;omega,
    g.sound b a e z _ (by unfold v;omega)] at c
  rw [show beat 0 587=true by decide,show t+587=959+(v+101) by unfold v;omega,
    g.sound b a e z _ (by unfold v;omega)] at w
  split at c
  · rename_i r
    exact .inl ⟨by unfold v at r;omega,m.mpr ⟨r.1,r.2.1⟩⟩
  rw [periodic d p v] at c
  split at w <;> simp_all only [Bool.false_eq_true,Bool.true_eq_false]

theorem Region.append (u : Region x r mark) (v : Region (run x r) s False) :
    Region x (r+s) mark := by
  refine ⟨u.blank,u.shows,?_⟩
  intro t l a
  by_cases h : t<r
  · rcases u.only _ h a with e|e
    · exact .inl e
    exact False.elim (stop v.blank a (by omega) (by omega))
  have z : trace (run x r) (t-r) := by
    intro i g
    rw [←run_add,show r+(t-r+i)=t+i by omega]
    exact a i g
  rcases v.only _ (by omega) z with ⟨_,f⟩|e
  · contradiction
  exact .inr (by omega)

theorem Region.decode (u : Region x r mark) (b : quiet (run x (r+19))) (l : t<r+19) :
    alarm.fires (run x t) ↔ t=959 ∧ mark := by
  constructor
  · intro h
    have a := confirms h
    by_cases g : t<r
    · rcases u.only t g a with e|e
      · exact e
      exact False.elim (stop b a (by omega) (by omega))
    exact False.elim (stop b a (by omega) (by omega))
  rintro ⟨rfl,w⟩
  exact u.shows w

end Rule30.ForwardLoom.B75.Strike
