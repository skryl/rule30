import Rule30.QuickLibraryCourierDecision

/-!
Repeated record access at the unbounded sequence of generated
addresses. Four visits restore every triple at any one phase. The
period map acts on the current data and does not inspect the visit
number. On consecutive visits the upper record always changes.
-/
namespace Rule30.Quick.Seven.Library.Courier
open Braid Seal

def visit (x : Row) (n m : Nat) := moving x (m*periodAt n)

def operation (j r : Int) (i l : Bool) := script (residue j r) (steering j r i l)

def loadTime (j r : Int) (i l : Bool) := contact j r+(operation j r i l).beginAt

structure Memory (x : Row) (j r : Int) (i l b : Bool) (n t : Nat) (s : Keys) : Prop
    extends Receiver x j r i l b n t s where
  far : 108≤hops j r

variable {x : Row} {j r : Int} {i l b : Bool} {n t : Nat} {s : Keys}

theorem memory (a : Seal.phase 0 j=64) (i l b : Bool) (n : Nat) (deep : 1478≤n) :
    ∃ r≤j+9-↑n, ∃ t s, Memory (seed j i l b) j r i l b n t s := by
  obtain ⟨r,hi,t,s,h⟩ := bank a i l b n (by omega)
  exact ⟨r,hi,t,s,h,by unfold hops; omega⟩

theorem Memory.call (h : Memory x j r i l b n t s) (m : Nat) :
    let y := visit x n m
    let u := contact j r
    let z := moving y u
    let z' := moving (intervene y j i l) (u-32)
    let q := steering j r i l
    let v := value j r i l b
    let p := operation j r i l
    moving y 32 (origin j i l)=send (i || l) b ∧
    z (slot (point j r) q)=v ∧ z' (slot (point j r) q)=(!v) ∧
    atDate z r p.beginAt=atDate z' r p.beginAt ∧
    Performs z r p v ∧ Performs z' r p (!v) ∧
    (atDate z' r p.writeAt).1=(!(atDate z r p.writeAt).1) ∧
    (atDate z' r p.writeAt).2.1=(!(atDate z r p.writeAt).2.1) := by
  obtain ⟨a,g⟩ := (h.again m).computed h.far
  obtain ⟨c,d,e,f,w,_⟩ := g.writes
  exact ⟨a,c,d,g.inputs,e,f,(Prod.mk.inj w).1,(Prod.mk.inj w).2⟩

theorem Memory.data (h : Memory x j r i l b n t s) (d : Bits) (tail : Row) :
    let u := loadTime j r i l
    let y := configure x r u d tail
    Memory y j r i l b n t s ∧ atDate y r u=d ∧
    atDate (Seal.edit y (j+8)) r u=d ∧
    atDate (intervene y j i l) r (u-32)=d ∧
    (∀ v<r-2, y v=tail v) := by
  intro u y
  have e : Upper r y x := putUpper _ _ _ _
  have v := h.toReceiver.copy e
  have a : atDate y r u=d := Seal.prepared e _ _ (putRead _ _ _ _)
  have t₁ := (v.program.literal_input h.far).inputs
  have t₂ := (v.program.computed h.far).2.inputs
  have ge : 32≤contact j r := by unfold contact; omega
  unfold atDate at t₁ t₂
  rw [←moving_add,←moving_add] at t₁ t₂
  rw [show contact j r-32+(script (residue j r) (steering j r i l)).beginAt=u-32 by
    unfold u loadTime operation; omega] at t₂
  refine ⟨⟨v,h.far⟩,a,t₁.symm.trans a,t₂.symm.trans a,fun k hk => ?_⟩
  simp only [y,configure,Seal.put,if_neg (show ¬r<k by omega),if_neg (show ¬r=k by omega),
    if_neg (show ¬r-1=k by omega),if_neg (show ¬r-2=k by omega)]

private theorem order_four (p : Keys) (d : Bits) :
    let f := Seal.map true p
    f (f (f (f d)))=d := by
  rcases p with ⟨a,b,c,v,w⟩
  rcases d with ⟨i,j,k⟩
  decide +revert +kernel

theorem Memory.recover (h : Memory x j r i l b n t s) (u : Nat) :
    ∃ p : Keys, ∀ m,
      let a := fun k => atDate (visit x n k) r u
      a (m+1)=Seal.map true p (a m) ∧ (a (m+1)).1=(!(a m).1) ∧ a (m+4)=a m := by
  have g : Flip (moving x u) (periodAt n) r := by
    rw [Flip,←moving_add,Nat.add_comm]
    exact h.station.front.later u
  obtain ⟨p,z⟩ := return_map g
  let a := fun k => atDate (visit x n k) r u
  have step (m : Nat) : a (m+1)=Seal.map true p (a m) := by
    have upper : Upper r (moving x (m*periodAt n+u)) (moving x u) :=
      h.station.front.returns _ _
    unfold a atDate visit
    rw [←moving_add,←moving_add,show (m+1)*periodAt n+u=m*periodAt n+u+periodAt n by
      rw [Nat.succ_mul]; omega,moving_add x (m*periodAt n+u),z _ upper]
  refine ⟨p,fun m => ⟨step m,?_,?_⟩⟩
  · change (a (m+1)).1=(!(a m).1)
    rw [step]
    simp [Seal.map]
  change a (m+4)=a m
  rw [show m+4=m+1+1+1+1 by omega,step,step,step,step]
  exact order_four _ _

end Rule30.Quick.Seven.Library.Courier
