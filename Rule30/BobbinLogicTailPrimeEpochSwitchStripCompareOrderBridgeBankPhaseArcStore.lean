import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankPhaseArcWindow

/-! Find the last write that created the departing distinction.
Until launch both branches continue with identical update signals
on that register, so its new value survives up to a common XOR. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Phase.Arc
open Carrier (ray)
open Rail (Pair)
open Trio (bit)

private theorem finalRise (f : Nat → Bool) {v t : Nat} (l : v≤t)
    (z : f v=false) (g : f t=true) :
    ∃b : Nat,v≤b ∧ b<t ∧ f b=false ∧ ∀r : Nat,b<r → r≤t → f r=true := by
  induction l with
  | refl => rw [z] at g;contradiction
  | step l ih =>
    rename_i u
    cases h : f u with
    | false =>
      refine ⟨u,l,by omega,h,?_⟩
      intro r a k
      rwa [show r=u+1 by omega]
    | true =>
      obtain ⟨b,w,d,e,c⟩ := ih h
      refine ⟨b,w,by omega,e,?_⟩
      intro r a k
      by_cases f : r=u+1
      · rwa [f]
      exact c _ a (by omega)

structure Held (x : Row) (i p b u : Nat) : Prop where
  before : b<u
  recent : u≤b+p
  split : rising x i p b
  opposite : ∀r : Nat,b<r → r≤u → gap x i p r=true
  same : ∀r : Nat,b<r → r<u → source x r i=source x (r+p) i

variable {x : Row} {i j p d u s h b : Nat}

theorem store (a : Pair x s i j (p+p) h) (l : s+p≤u) (e : signal x i j p d u) :
    ∃b : Nat,s≤b ∧ Held x i p b u := by
  have z := opposite a (show s≤u-p by omega)
  rw [Nat.sub_add_cancel (by omega),e.1] at z
  have v := (show ∀c : Bool,true=(!c) → c=false by decide) _ z
  obtain ⟨b,g,w,f,m⟩ := finalRise (gap x i p) (show u-p≤u by omega) v e.1
  refine ⟨b,by omega,w,by omega,⟨f,m _ (by omega) w⟩,m,?_⟩
  intro r l c
  have d := m r l (by omega)
  have y := m (r+1) (by omega) c
  rw [gap,bit,bit] at d
  rw [gap,bit,bit,show r+1+p=r+p+1 by omega,(a.left r (by omega)).write,
    (a.left (r+p) (by omega)).write] at y
  exact (show ∀a b c d : Bool,(a ^^ b)=true → (a ^^ c ^^ (b ^^ d))=true →
    c=d by decide) _ _ _ _ d y

theorem mask (g : Held x i p b u) (r : Nat) (l : b<r) (k : r≤u) :
    (bit x i (b+1) ^^ bit x i r)=(bit x i (b+1+p) ^^ bit x i (r+p)) := by
  have c := g.opposite r l k
  have f := g.split.2
  rw [gap] at c f
  exact (show ∀a b c d : Bool,(a ^^ b)=true → (c ^^ d)=true →
    (a ^^ c)=(b ^^ d) by decide) _ _ _ _ f c

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Phase.Arc
