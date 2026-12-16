import Rule30.CouplerDriveRoot
import Rule30.Cascade

/-! A negative strip test gives a uniform upper bound on the number
of consecutive low samples, independent of the initial eastern tail. -/
namespace Rule30.Coupler.Wicket.Cell.Drive.Graph

set_option maxRecDepth 4096
set_option maxHeartbeats 420000
set_option Elab.async false

def Numbered (g : Net) (m : Nat) := ∃f : g.Vertex → Nat,
    (∀u,f u<m) ∧ ∀u v,f u=f v → u=v
def Segment (g : Net) (m : Nat) :=
    ∃s : Nat → g.Vertex,∃b : Nat → Bool,∀t<m,g.edge (s t) (b t) (s (t+1))
def Actual (g : Net) (m : Nat) :=
    ∃s : Nat → g.Vertex,∃y : Nat → Half,∀t<m,
      g.edge (s t) (y t 0) (s (t+1)) ∧ y (t+1)=stepAt (g.last (s t)) (y t)

variable {g : Net} {m n : Nat} {p : Test} {u : Half}

theorem label (f : Numbered g m) (n : Nat) : Numbered (layer g n) (m*2^n) := by
  induction n generalizing g m with
  | zero => simpa [layer] using f
  | succ n ih =>
    have e : Numbered (widen g) (m*2) := by
      obtain ⟨f,q,r⟩ := f
      refine ⟨fun s => 2*f s.1+s.2.toNat,?_,?_⟩
      · rintro ⟨s,b⟩
        have a := q s
        cases b <;> simp <;> omega
      rintro ⟨s,b⟩ ⟨t,c⟩ d
      cases b <;> cases c <;> simp at d ⊢ <;> first | omega | exact Prod.ext (r s t (by omega)) rfl
    rw [layer,Nat.pow_succ,Nat.mul_comm (2^n),←Nat.mul_assoc]
    exact ih e

theorem count (p : Test) (n : Nat) : Numbered (layer (clock p) n) (22*2^n) :=
  label (g:=clock p) ⟨Fin.val,Fin.isLt,fun _ _ => Fin.ext⟩ n

theorem close (f : Numbered g m) (e : Segment g m) : Walk g := by
  obtain ⟨v,b,d⟩ := f
  obtain ⟨s,c,r⟩ := e
  obtain ⟨i,j,l,q,z⟩ := Cascade.duplicate m (fun t => v (s t)) (fun t => b _)
  have u := d _ _ z
  refine ⟨fun t => s (i+t%(j-i)),fun t => c (i+t%(j-i)),?_⟩
  intro t
  have w := Nat.mod_lt t (show 0<j-i by omega)
  have h := r (i+t%(j-i)) (by omega)
  dsimp only
  rw [←Nat.mod_add_mod]
  by_cases e : t%(j-i)+1=j-i
  · rw [e,Nat.mod_self,Nat.add_zero,u]
    rwa [show i+t%(j-i)+1=j by omega] at h
  rw [Nat.mod_eq_of_lt (by omega : t%(j-i)+1<j-i),←Nat.add_assoc]
  exact h

theorem actual (e : Actual g m) : Actual (widen g) m := by
  obtain ⟨s,y,w⟩ := e
  refine ⟨fun t => (s t,y t 0),fun t i => y t (i+1),?_⟩
  intro t l
  have z := w t l
  refine ⟨⟨z.1,congrFun z.2 0⟩,?_⟩
  funext i
  cases i with
  | zero => exact congrFun z.2 1
  | succ i => exact congrFun z.2 (i+2)

theorem follow (e : Actual g m) (n : Nat) : Segment (layer g n) m := by
  induction n generalizing g with
  | zero =>
    obtain ⟨s,y,w⟩ := e
    exact ⟨s,fun t => y t 0,fun t l => (w t l).1⟩
  | succ n ih => exact ih (actual e)

theorem testPrefix (e : accepts p (22*2^n) u) : Walk (layer (clock p) n) := by
  apply close (count p n)
  apply follow
  refine ⟨fun t => (⟨t%22,by omega⟩ : Fin 22),evolve u,?_⟩
  intro t l
  refine ⟨⟨e t l,by dsimp;omega⟩,?_⟩
  funext i
  cases i with
  | zero =>
    change localRule (east t) _ _=localRule (east (t%22)) _ _
    simp [east]
  | succ i => rfl

theorem forceHigh (d : ¬Walk (layer (clock low) n)) {x : Row} {a : Int}
    (h : Loaded x a) : ∃j,j<2^n ∧ run x (22*j) (a+10)=true := by
  apply Classical.byContradiction
  intro f
  have s : Sleep x a (2^n) := by
    intro j l
    cases e : run x (22*j) (a+10) with
    | false => rfl
    | true => exact False.elim (f ⟨j,l,e⟩)
  apply d
  apply testPrefix (u:=tail x a)
  intro t l b
  rw [←couple h s (by omega),tail,Int.natCast_zero,Int.add_zero,
    show t=22*(t/22) by omega]
  exact s _ (by omega)

end Rule30.Coupler.Wicket.Cell.Drive.Graph
