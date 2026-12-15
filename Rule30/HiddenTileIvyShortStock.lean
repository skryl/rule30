import Rule30.HiddenTileIvyThree

/-! Every pair of bits occurs at any prescribed nonzero lag of up to half a turn. -/
namespace Rule30.HiddenTile.Ivy.Short
open Willow (Slot older)
open Twig (rhythm state)
open Rotor.Front.Pair.Compass (bit)

variable {x : Row} {i : Slot} {t u q k d : Nat}

def base (u : Nat) := bit (17+10*↑u)

set_option maxHeartbeats 8000000 in
private theorem stock :
    ∀d : Fin 101,0<d.val → ∀a b : Bool, (List.range 41).any
      (fun u => base (165+u)==a && base (165+u+d.val)==b)=true := by
  decide +kernel

theorem periodic (v u : Nat) (h : v%101=u%101) : base v=base u :=
  bit.same (by omega)

theorem plain (i : Slot) (v : Nat) (h : 164<v) : wave i v=base v :=
  ordinary i v h


theorem copies (i : Slot) (l : 0<d) (z : d%101=0) (m : u=5 ∨ u=18) :
    wave i (u+d)=base u := by
  have e := periodic (u+d) u (by omega)
  by_cases v : 164<u+d
  · exact (plain i _ v).trans e
  have h : d=101 := by omega
  subst d
  rcases m with rfl|rfl
  · exact (by decide : ∀i : Slot,wave i (5+101)=base 5) _
  exact (by decide : ∀i : Slot,wave i (18+101)=base 18) _

theorem equalBits (a : Bool) (z : d%101=0) :
    ∃u,u≤205 ∧ ∀i j : Slot,wave i u=a ∧ wave j (u+d)=a := by
  let u := if a then 168 else 165
  have e : base u=a := by cases a <;> decide +revert
  have m : 164<u ∧ u≤205 := by unfold u;split <;> decide
  exact ⟨u,m.2,fun i j => ⟨(plain i u m.1).trans e,
    (plain j _ (by omega : 164<u+d)).trans ((periodic _ _ (by omega : (u+d)%101=u%101)).trans e)⟩⟩


theorem everyPair (a b : Bool) (l : 0<d) :
    ∃u,u≤205 ∧ ∀i j : Slot,wave i u=a ∧ wave j (u+d)=b := by
  by_cases z : d%101=0
  · cases a <;> cases b
    · exact equalBits _ z
    · exact ⟨5,by decide,fun i j => ⟨(by decide : ∀i : Slot,wave i 5=false) i,
        (copies j l z (Or.inl rfl)).trans (by decide)⟩⟩
    · exact ⟨18,by decide,fun i j => ⟨(by decide : ∀i : Slot,wave i 18=true) i,
        (copies j l z (Or.inr rfl)).trans (by decide)⟩⟩
    exact equalBits _ z
  have s := stock ⟨d%101,by omega⟩ (by dsimp;omega) a b
  simp only [List.any_eq_true,List.mem_range,Bool.and_eq_true,beq_iff_eq] at s
  obtain ⟨u,h,p,v⟩ := s
  refine ⟨165+u,by omega,fun i j => ⟨(plain i _ (by omega)).trans p,?_⟩⟩
  rw [plain j _ (by omega),periodic (165+u+d) (165+u+d%101) (by omega)]
  exact v

end Rule30.HiddenTile.Ivy.Short
