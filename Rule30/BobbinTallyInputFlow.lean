import Rule30.BobbinTallyInput

/-! The displacement of the vote bank persists for two sweeps even
when the operand cells alone are replaced. The unused carry slot
contributes its own displacement one sweep later. -/
namespace Rule30.ForwardLoom.Bobbin.Trit.Tally
open HiddenTile.Ivy.Fifo (Word line)
open Fifo (phase scan children)
open Weft (Maps Port)
set_option Elab.async false


def pending (u : Word) (k : Nat) :=
  ∃v w,Maps u v ∧ Maps v w ∧ v.length=5*k ∧ w.length=5*k

theorem double (r : Nat) (x y : Bool) :
    pending (Gate.cell r x y) (r+3+y.toNat) := by
  have q : ∃z,Maps (Gate.emit x y) z ∧ z.length=5*(1+y.toNat) := by
    cases x <;> cases y
    · exact ⟨Z,⟨rfl,rfl⟩,rfl⟩
    · exact ⟨Z++P,⟨rfl,rfl⟩,rfl⟩
    · exact ⟨Y,⟨rfl,rfl⟩,rfl⟩
    exact ⟨Y++P,⟨rfl,rfl⟩,rfl⟩
  obtain ⟨z,g,s⟩ := q
  refine ⟨_,_,Gate.unit r x y,Weft.joined (Weft.joined (Weft.stable r) g) Gate.stableGuard,?_,?_⟩
  · rw [List.length_append,Gate.printedSize,show guard.length=10 from rfl]
    omega
  rw [List.length_append,List.length_append,copies.length,show Y.length=5 from rfl,s,
    show guard.length=10 from rfl]
  omega

variable {a b : Word}

theorem carried (r : Nat) (l : b.length=a.length) :
    pending (bank r a b) (offset r a.length+total b) := by
  induction a generalizing b with
  | nil =>
    cases b with
    | cons => contradiction
    | nil => exact ⟨[],[],⟨rfl,rfl⟩,⟨rfl,rfl⟩,rfl,rfl⟩
  | cons x a ih =>
    cases b with
    | nil => contradiction
    | cons y b =>
      obtain ⟨v,w,f,g,l,m⟩ := ih (Nat.succ.inj l)
      obtain ⟨p,q,u,t,j,k⟩ := double r x y
      refine ⟨_,_,Weft.joined u f,Weft.joined t g,?_,?_⟩
      · rw [List.length_append,j,l,List.length_cons,offsetNext,total]
        omega
      rw [List.length_append,k,m,List.length_cons,offsetNext,total]
      omega

theorem later (c : Bool) (r : Nat) :
    (slot (direct c) (3*r+1)).length=5*(r+3) ∧
    (slot (direct c) (3*r+2)).length=5*(r+3+c.toNat) ∧
    (slot (direct c) (3*r+1))[loc r 0 0]?=some c := by
  refine ⟨?_,?_,?_⟩
  · rw [slotWidth]
    cases c <;> simp [direct] <;> omega
  · rw [slotWidth]
    cases c <;> simp [direct] <;> omega
  rw [slot,loc,offset,Nat.mul_zero,Nat.zero_add,Nat.add_zero r,
    show (3*r+1)/3=r by omega,show clock (3*r+1)=1 from Fin.ext (show (3*r+1)%3=1 by omega),
    List.getElem?_append_right (by rw [copies.length,show Y.length=5 from rfl];omega),
    copies.length,show Y.length=5 from rfl,Nat.add_sub_cancel_left]
  cases c <;> rfl

def pre (u : Word) (c : Bool) (r n m : Nat) :=
    u[loc r 0 0]?=some c ∧ u.length=5*(offset r (1+n)+m) ∧
    ∃v,Maps u v ∧ v.length=5*(offset r (1+n)+m+c.toNat)

theorem push (r : Nat) (c : Bool) (l : b.length=a.length) :
    ∃u,Maps (input r c a b) u ∧ pre u c r a.length (total b) := by
  obtain ⟨v,w,p,q,h,g⟩ := carried r l
  obtain ⟨f,i,t⟩ := later c r
  refine ⟨_,Weft.joined (Trit.shift _ _) p,?_,?_,_,Weft.joined (Trit.shift _ _) q,?_⟩
  · exact (List.getElem?_append_left (List.getElem?_eq_some_iff.mp t).choose).trans t
  · rw [List.length_append,f,h,offsetSum,show offset r 1=r+3 from Nat.mul_one _]
    omega
  rw [List.length_append,i,g,offsetSum,show offset r 1=r+3 from Nat.mul_one _]
  omega


end Rule30.ForwardLoom.Bobbin.Trit.Tally
