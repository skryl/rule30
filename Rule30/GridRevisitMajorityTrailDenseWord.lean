import Rule30.GridRevisitMajorityTrailDense

/-!
A raw register occupies consecutive sites 0 through 2n. The surrounding row is independent of the register. A single moving zero window reads one exact word, including every single-bit variant.
-/
namespace Rule30.Grid.Revisit.Majority.Trail.Dense
open Ruler (frame)
set_option maxHeartbeats 3500000
set_option maxRecDepth 3500
set_option Elab.async false
variable {x y z : Row} {j i : Int} {n d k p t : Nat}

variable {u v : List Bool}

def load (u : List Bool) (x : Row) : Row := fun i=>
  if h : 0≤i ∧ i.toNat<u.length then u[i.toNat]'h.2 else x i

theorem pin (u : List Bool) (x : Row) (l : k<u.length) : load u x k=u[k] := by
  simp [load,l]

theorem outside (l : j<0 ∨ u.length≤j) : load u x j=x j := by
  exact dif_neg (by omega)

theorem recover (a : u.length=v.length) (h : load u x=load v x) : u=v := by
  apply List.ext_getElem a
  intro i l r
  rw [←pin _ x l,←pin _ x r,h]

theorem detected (a : u.length=2*n+1) (b : v.length=2*n+1) (h : Window (load u x) t n) :
    Window (load v x) t n ↔ v=u := by
  constructor
  · intro m
    apply Classical.byContradiction
    intro ne
    have g : load u x≠load v x := fun e=>ne (recover (a.trans b.symm) e).symm
    obtain ⟨j,d⟩ := exists_rightmost (r:=2*↑n) g (fun i l=> by
      rw [outside (u:=u) (by omega),outside (u:=v) (by omega)])
    have c : 0≤j ∧ j≤2*n := by
      apply Classical.byContradiction
      intro e
      apply d.1
      rw [outside (u:=u) (by omega),outside (u:=v) (by omega)]
    exact reject h d c.1 c.2 m
  rintro rfl
  exact h

theorem observed (a : u.length=2*n+1) (b : v.length=2*n+1) (h : Window (load u x) t n)
    (ne : v≠u) :
    ∃s≤n,Rule30.run (load v x) (t+s) (↑(t+s:Nat))=true := by
  have f : ¬Window (load v x) t n := fun q=>ne ((detected a b h).mp q)
  unfold Window at f
  simpa [Classical.not_forall] using f

def Register (x : Row) (n T : Nat) :=
  ∀u : List Bool,u.length=2*n+1 → ∃t≤T,∀v : List Bool,v.length=2*n+1 →
    (Window (load v x) t n ↔ v=u)

theorem correct (h : ∀u : List Bool,u.length=2*n+1 → ∃t≤d,Window (load u x) t n) :
    Register x n d := by
  intro u a
  obtain ⟨t,l,w⟩ := h u a
  exact ⟨t,l,fun _ b=>detected a b w⟩

theorem Register.distinguish (h : Register x n d) (a : u.length=2*n+1) (b : v.length=2*n+1)
    (ne : v≠u) :
    ∃t≤d+n,Rule30.run (load u x) t t=false ∧ Rule30.run (load v x) t t=true := by
  obtain ⟨t,l,w⟩:=h u a
  have f:=(w u a).mpr rfl
  obtain ⟨s,r,g⟩:=observed a b f ne
  exact ⟨t+s,by omega,f s r,g⟩

end Rule30.Grid.Revisit.Majority.Trail.Dense
