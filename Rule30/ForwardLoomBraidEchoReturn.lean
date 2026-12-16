import Rule30.ForwardLoomBraidEchoGates

/-! The same column visibly loses its dependence on both inputs,
then recovers their gate result after the moving packet reset. -/
namespace Rule30.ForwardLoom.Braid.Echo
open Seam Watched.Control

def reserve : Nat → Rail → Rail
  | 0,y => y
  | k+1,y => shove (reserve k y) true

theorem burning (k : Nat) (p : Rail) (x j : Nat) (l : j≤k) :
    run (Watched.Control.build (reserve k p) x) j=
      Watched.Control.build (reserve (k-j) p) (high j x) := by
  induction j generalizing k x with
  | zero => rfl
  | succ j ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [show j+1=1+j by omega,run_add]
      have e : run (Watched.Control.build (reserve (k+1) p) x) 1=
          Watched.Control.build (reserve k p) (Watched.tick true x) :=
        Watched.Control.one _ _ _ (by simp)
      rw [e,ih k _ (by omega),show 1+j=j+1 by omega,high,Nat.succ_sub_succ_eq_sub]

variable (a b s u : Bool) (w : Word)

theorem column (j : Nat) (l : j≤12) :
    run (gateRow a b s u w) j 45=(trace (value a b ^^ u)).testBit j := by
  have e : mid w=reserve 12 (rail w) := rfl
  rw [gateRow,e,burning _ _ _ _ l,show (45:Int)=1+↑(44:Nat) by decide,right]
  exact pinTrace a b s u ⟨j,by omega⟩

theorem recovered :
    let X := gateRow a b s u w
    let d := value a b ^^ u
    X 45=d ∧ run X 1 45=true ∧ run X 3 45=false ∧ run X 12 45=d ∧
      Block (view (run X 12) 27) ⟨true,true,false,s⟩ := by
  dsimp only
  have h := twoPins a b s u false false w
  simp only [old,Bool.xor_false] at h
  rw [oldBit,column _ _ _ _ _ 1 (by decide),column _ _ _ _ _ 3 (by decide),
    (stage2 _ _ _ _ _).eq]
  exact ⟨rfl,(by cases (value a b ^^ u) <;> decide),(by cases (value a b ^^ u) <;> decide),h.1,h.2.2⟩

theorem ordinary :
    let X := seed a b s w
    run X 12 45=value a b ∧ run X 13 45=true ∧ run X 15 45=false ∧
      run X 24 45=value a b ∧ Block (view (run X 24) 27) ⟨true,true,false,s⟩ := by
  have h := recovered a b s false w
  simp only [Bool.xor_false] at h
  dsimp only
  rw [show (13:Nat)=12+1 by rfl,show (15:Nat)=12+3 by rfl,
      show (24:Nat)=12+12 by rfl,run_add _ 12 1,run_add _ 12 3,run_add _ 12 12,
      (stage1 _ _ _ _).eq]
  exact h

end Rule30.ForwardLoom.Braid.Echo
