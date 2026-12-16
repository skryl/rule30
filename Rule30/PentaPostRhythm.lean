import Rule30.PentaPost

/-! Two rows with identical eastern preparations cannot both hide
a sufficiently distant western difference behind a periodic
stationary trace. No conditions on the surrounding ether. -/
namespace Rule30.Penta.Post.Rhythm
set_option Elab.async false

def Steady (x : Row) (i : Int) (T p : Nat) :=
  ∀t≥T,run x (t+p) i=run x t i

def Break (x : Row) (i : Int) (T p D : Nat) :=
  ∃t≥T,t+p≤D ∧ run x (t+p) i≠run x t i

def Quiet (x : Row) (i : Int) (T K : Nat) :=
  ∃p,0<p ∧ p≤K ∧ Steady x i T p

variable {x y : Row} {i j : Int} {T D p q K : Nat}

theorem crossing (h : Rightmost x y (i-↑D)) :
    (∀d<D,run x d i=run y d i) ∧ run x D i≠run y D i := by
  constructor
  · exact fun d e => (h.after d).2 _ (by omega)
  have e := (h.after D).1
  rw [Int.sub_add_cancel] at e
  exact e

theorem same (h : Rightmost x y (i-↑D)) (a : 0<p) (e : T+p≤D) :
    Break x i T p D ∨ Break y i T p D := by
  obtain ⟨before,diff⟩ := crossing h
  have f := before (D-p) (by omega)
  by_cases g : run x D i=run x (D-p) i
  · right
    refine ⟨D-p,by omega,by omega,?_⟩
    rw [Nat.sub_add_cancel (by omega : p≤D),←f,←g]
    exact Ne.symm diff
  left
  exact ⟨D-p,by omega,by omega,by rw [Nat.sub_add_cancel (by omega : p≤D)];exact g⟩

theorem pair (h : Rightmost x y (i-↑D)) (a : 0<p) (b : 0<q) (e : T+p+q≤D) :
    Break x i T p D ∨ Break y i T q D := by
  apply Classical.byContradiction
  intro no
  have r (t : Nat) (l : T≤t) (u : t+p≤D) : run x (t+p) i=run x t i :=
    Classical.byContradiction fun f => no (.inl ⟨_,l,u,f⟩)
  have s (t : Nat) (l : T≤t) (u : t+q≤D) : run y (t+q) i=run y t i :=
    Classical.byContradiction fun f => no (.inr ⟨_,l,u,f⟩)
  obtain ⟨before,diff⟩ := crossing h
  let d := D-p-q
  have l : T≤d := by unfold d;omega
  have u : d+p+q=D := by unfold d;omega
  apply diff
  calc
    _ = run x (d+q) i := by
      have f := r (d+q) (by omega) (by omega)
      rwa [show d+q+p=D by omega] at f
    _ = run y (d+q) i := before _ (by omega)
    _ = run y d i := s d l (by omega)
    _ = run x d i := (before _ (by omega)).symm
    _ = run x (d+p) i := (r d l (by omega)).symm
    _ = run y (d+p) i := before _ (by omega)
    _ = run y D i := by rw [←u,s _ (by omega) (by omega)]

theorem incompatible (h : Rightmost x y (i-↑D)) (e : T+2*K≤D) :
    ¬(Quiet x i T K ∧ Quiet y i T K) := by
  rintro ⟨⟨p,a,v,r⟩,⟨q,b,w,s⟩⟩
  rcases pair (T:=T) h a b (by omega) with ⟨t,l,_,f⟩|⟨t,l,_,f⟩
  · exact f (r t l)
  exact f (s t l)

theorem rigid (a : Quiet x i T K) (b : Quiet y i T K)
    (h : ∀z>i-↑(T+2*K),x z=y z) : x=y := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨j,f⟩ := exists_rightmost ne h
  have g : j≤i-↑(T+2*K) := Int.le_of_not_gt (fun u => f.1 (h j u))
  apply incompatible (D:=(i-j).toNat) _ (by omega) ⟨a,b⟩
  rw [show i-↑(i-j).toNat=j by omega]
  exact f

end Rule30.Penta.Post.Rhythm
