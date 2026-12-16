import Rule30.PentaTollSwiftHoldPaths

/-! Smallest periodic set of admissions containing the initial
addresses and closed under every possibly high tap. Nodes are
residues modulo P. The edge test has no phase or input argument. -/
namespace Rule30.Penta.Toll.Swift.Hold.Reach
open Nine.Code
set_option Elab.async false
variable {α : Type} (c : Nine.Code α) (roots : List α) (lamp : α → Nat → Bool)

def edge (a b : Nat) := (List.range 3).any fun i =>
  lamp (c.address a) i && b == c.route 1 (3*a+i)%c.period

def gate (j : Nat) := roots.any fun u =>
  Paths.walk (edge c lamp) c.period (c.root u) (j%c.period)

theorem modulo {β : Type} {f : Nat → β} (h : ∀j i,f (j+c.period*i)=f j) (j : Nat) :
    f (j%c.period)=f j := by
  have a := h (j%c.period) (j/c.period)
  rw [Nat.add_comm,Nat.div_add_mod] at a
  exact a.symm

theorem move (j i : Nat) (l : i<3) :
    c.route 1 (3*(j%c.period)+i)%c.period=c.route 1 (3*j+i)%c.period := by
  rw [route,route,show (3*(j%c.period)+i)/3=j%c.period by omega,show (3*j+i)/3=j by omega,
    modulo c c.sameTrit j]
  simp only [Nat.add_mod,Nat.mul_mod,Nat.mod_mod]

theorem same (j : Nat) : gate c roots lamp (j+c.period)=gate c roots lamp j := by
  rw [gate,gate,Nat.add_mod_right]

theorem start {u : α} (m : u∈roots) : gate c roots lamp (c.root u)=true := by
  rw [gate,List.any_eq_true,Nat.mod_eq_of_lt (c.rootRange u).2]
  exact ⟨u,m,Paths.base _ _ _ _ (.inl rfl)⟩

theorem closed {j i : Nat} (a : gate c roots lamp j=true) (l : i<3)
    (h : lamp (c.address j) i=true) : gate c roots lamp (c.route 1 (3*j+i))=true := by
  rw [gate,List.any_eq_true] at a ⊢
  obtain ⟨u,m,p⟩ := a
  refine ⟨u,m,Paths.join _ (Nat.mod_lt _ c.pos) p (Paths.base _ _ _ _ (.inr ?_))⟩
  rw [edge,List.any_eq_true]
  exact ⟨i,List.mem_range.mpr l,by rw [modulo c c.sameAddress j,move c _ _ l,h];simp⟩

theorem least {S : Nat → Prop} (r : ∀u,u∈roots → S (c.root u))
    (step : ∀a i,S a → i<3 → lamp (c.address a) i=true → S (c.route 1 (3*a+i)%c.period))
    {j : Nat} (h : gate c roots lamp j=true) : S (j%c.period) := by
  rw [gate,List.any_eq_true] at h
  obtain ⟨u,m,p⟩ := h
  refine Paths.stable _ ?_ (r u m) p
  intro a b t e
  simp only [edge,List.any_eq_true,List.mem_range,Bool.and_eq_true,beq_iff_eq] at e
  obtain ⟨i,l,v,rfl⟩ := e
  exact step a i t l v

theorem west {j i : Nat} (a : c.openAt j=true) (l : i<3) :
    c.fromEast (c.route 1 (3*j+i))=false := by
  have g := c.fromEastPeriod (3*(3*j+i)+c.tritAt j) 1
  have b := c.tritBound j
  rw [route,show (3*j+i)/3=j by omega,Nat.add_assoc,Nat.add_comm,g,fromEast,
    show (3*(3*j+i)+c.tritAt j)/81=j/9 by omega,decide_eq_false_iff_not]
  rw [openAt,decide_eq_true_eq] at a
  omega

theorem known {j : Nat} (h : gate c roots lamp j=true) :
    c.openAt j=true ∧ (c.fromEast j=true → ∃u,u∈roots ∧ j%c.period=c.root u) := by
  rw [←modulo c c.openPeriod j,←modulo c c.fromEastPeriod j]
  apply least c roots lamp
    (S:=fun a => c.openAt a=true ∧ (c.fromEast a=true → ∃u,u∈roots ∧ a=c.root u)) _ _ h
  · intro u m
    have a := c.openRoot u 0
    rw [Nat.mul_zero,Nat.zero_add] at a
    exact ⟨a,fun _ => ⟨u,m,rfl⟩⟩
  intro a i u l _
  have z : c.openAt ((3*a+i)/3)=true := by rw [show (3*a+i)/3=a by omega];exact u.1
  rw [modulo c c.openPeriod,modulo c c.fromEastPeriod,west c u.1 l]
  exact ⟨(by rw [route,Nat.mul_one];exact (openCopy z _ (c.tritBound _)).mpr rfl),
    fun b => False.elim (Bool.false_ne_true b)⟩

end Rule30.Penta.Toll.Swift.Hold.Reach
