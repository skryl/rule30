import Rule30.PentaTollSwiftRepeat
import Rule30.PentaTollSwiftLineQueue

/-! One sample per group suffices. Seed positions are the roots
divided by three with their common low trit removed. Every return
goes from lamp k to group P/3+k without a trit lookup. -/
namespace Rule30.Penta.Toll.Swift.Nine.Code
set_option Elab.async false
variable {α : Type} (c : Code α)

theorem aligned : c.period%3=0 := by
  have a : c.window=1+(c.depth+1+c.depth) := by unfold window;omega
  rw [period,a,Nat.pow_add]
  simp only [Nat.pow_one]
  omega

def startBit (w : List α) (g : Nat) := c.seedBit w (3*g+2)
def laterBit (v : Nat → Bool) (g : Nat) := if g<c.period/3 then false else v (g-c.period/3)

theorem start_iff (w : List α) (g : Nat) :
    c.startBit w g=true ↔ ∃i,∃h : i<w.length,g=c.period/3*(w.length+i)+c.root w[i]/3 := by
  have m (i : Nat) : c.period*(w.length+i)=3*(c.period/3*(w.length+i)) := by
    rw [←Nat.mul_assoc,show 3*(c.period/3)=c.period by have := c.aligned;omega]
  rw [startBit,c.seedBit_iff]
  constructor
  · rintro ⟨i,h,r⟩
    rw [m] at r
    exact ⟨i,h,by omega⟩
  rintro ⟨i,h,rfl⟩
  exact ⟨i,h,by rw [m];unfold root;omega⟩

theorem startAt (w : List α) (j : Nat) (a : c.openAt j=true) :
    c.startBit w (j/3)=c.seedBit w j := by
  rw [startBit]
  apply Bool.eq_iff_iff.mpr
  rw [c.seedBit_iff,c.seedBit_iff]
  constructor
  · intro h
    have z : c.openAt (3*(j/3)+2)=true := by
      obtain ⟨i,b,r⟩ := h
      rw [r]
      exact c.openRoot _ _
    have t : c.openAt (3*(j/3)+j%3)=true := by rwa [Nat.div_add_mod]
    have u := unique (by omega) (by decide) t z
    rwa [show 3*(j/3)+2=j by omega] at h
  intro h
  have r : j%3=2 := by
    obtain ⟨i,b,rfl⟩ := h
    have m := c.aligned
    rw [Nat.add_mod,Nat.mul_mod,m]
    unfold root
    omega
  rwa [show 3*(j/3)+2=j by omega]

theorem laterAt (v : Nat → Bool) (j : Nat) :
    c.laterBit v (j/3)=hold c.period v j := by
  have m := c.aligned
  simp only [laterBit,hold,show (j/3<c.period/3)=(j<c.period) by apply propext;omega,
    show j/3-c.period/3=(j-c.period)/3 by omega]

/-- The receiving constraint concerns just one cell for any group
that has an enabled slot. Others are unrestricted. -/
def Single (w : List α) (u v : Nat → Bool) :=
  ∀g,(∃r,r<3 ∧ c.openAt (3*g+r)=true) → u g=(c.startBit w g || c.laterBit v g)

variable {c} {w : List α} {u v : Nat → Bool}

theorem Single.echo (h : c.Single w u v) : c.Echo w (fun j => u (j/3)) v := by
  intro j a
  have r := h (j/3) ⟨j%3,by omega,by rwa [Nat.div_add_mod]⟩
  rwa [c.startAt w j a,c.laterAt] at r

theorem Single.line (h : c.Single w u v)
    (active : ∀k,v k=true → c.filter (fun j => u (j/3)) (k/3)=true) :
    c.Line w (c.filter (fun j => u (j/3))) v := h.echo.line active

end Rule30.Penta.Toll.Swift.Nine.Code
