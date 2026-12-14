import Rule30.QuickLibraryChain

/-!
The first differing mask realizes a one-tick controlled write.
Two ticks suffice for a conditional write on a second site. The
source, both initial data cells and both writes are raw cells.
-/
namespace Rule30.Quick.Seven.Library.Chain
open Braid

structure Plan where
  delay : Nat
  sign : Bool
  gate : Bool
  deriving DecidableEq, Repr

def Plan.issue (l : Plan) (a : Bool) := a ^^ l.sign

def Plan.fire (l : Plan) (p b m : Nat) := slot p (b+l.delay) m

structure Link (x : Row) (p : Nat) (r s : Int) (b : Nat) (l : Plan) : Prop where
  prior : Flip x p r
  next : Flip x (2*p) s
  fast : l.delay<p
  clear : ∀ i<l.delay, mask x s (b+i)=mask x s (p+(b+i))
  drive : ∀ m, mask x s (l.fire p b m)=l.issue (moving x (slot p b m) r)
  line : ∀ m, near x s (l.fire p b m)=(mask x s (l.fire p b m) && l.gate)

variable {x : Row} {r s : Int} {p b : Nat} {l : Plan}

def equalPair (x : Row) (s : Int) (t : Nat) := moving x t (s-1) == moving x t s

theorem auxiliary (x : Row) (s : Int) (t : Nat) :
    moving x (t+2) (s-2)=(moving x t (s-2) ^^ (mask x s t && equalPair x s t)) := by
  rw [moving_step,show s-2+1=s-1 by omega,show s-2+2=s by omega,moving_step,
    show s-2+1=s-1 by omega,show s-2+2=s by omega,moving_step,moving_step,
    show s-1+1=s by omega,show s-1+2=s+1 by omega,equalPair,mask,near]
  cases moving x t (s-2) <;> cases moving x t (s-1) <;> cases moving x t s <;>
    cases moving x t (s+1) <;> cases moving x t (s+2) <;> rfl

theorem Link.writes (h : Link x p r s b l) (m : Nat) :
    let t := l.fire p b m
    let q := l.issue (moving x (slot p b m) r)
    let z := moving x t
    moving x (t+1) s=(z s ^^ q) ∧
      moving x (t+1) (s-1)=(z (s-1) ^^ (z s || (q && l.gate))) ∧
      moving x (t+2) (s-2)=(z (s-2) ^^ (q && (z (s-1) == z s))) := by
  simp only
  rw [←h.drive m,←h.line m,auxiliary]
  refine ⟨moving_step _ _ _,?_,rfl⟩
  rw [moving_step,show s-1+1=s by omega,show s-1+2=s+1 by omega]
  rfl

theorem Link.four (h : Link x p r s b l) (m : Nat) (a v : Bool) :
    ∃ i<4, moving x (slot p b (m+i)) r=a ∧ moving x (l.fire p b (m+i)) s=v := by
  have u : ∃ i<2, moving x (slot p b (m+i)) r=a := by
    by_cases e : moving x (slot p b m) r=a
    · exact ⟨0,by decide,e⟩
    refine ⟨1,by decide,?_⟩
    rw [source h.prior]
    cases g : moving x (slot p b m) r <;> cases a <;> simp [g] at e ⊢
  obtain ⟨i,lt,q⟩ := u
  by_cases e : moving x (l.fire p b (m+i)) s=v
  · exact ⟨i,by omega,q,e⟩
  refine ⟨i+2,by omega,?_⟩
  rw [show m+(i+2)=m+i+2 by omega,source h.prior,source h.prior,Bool.not_not]
  refine ⟨q,?_⟩
  unfold Plan.fire at *
  rw [target h.next]
  cases g : moving x (slot p (b+l.delay) (m+i)) s <;> cases v <;> simp [g] at e ⊢

theorem Link.complete (h : Link x p r s b l) (m : Nat) (q v : Bool) :
    ∃ i<4, mask x s (l.fire p b (m+i))=q ∧ moving x (l.fire p b (m+i)) s=v := by
  obtain ⟨i,lt,a,u⟩ := h.four m (q ^^ l.sign) v
  exact ⟨i,lt,by rw [h.drive,a,Plan.issue];simp,u⟩

theorem Link.target (h : Link x p r s b l) : s<r := separated h.prior h.next

end Rule30.Quick.Seven.Library.Chain
