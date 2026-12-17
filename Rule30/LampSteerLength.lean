import Rule30.LampSteerPattern

/-! Minimal width for a contiguous one-row detector on the protected
side of this station. Every four-bit word already occurs in the plate. -/
namespace Rule30.LampSteer
open Plan.Packed Quick.Seven.Library.Steer
open Quick.Seven.Library.Steer.Motor
open Quick.Seven.Library.Steer.Motor.Signal
set_option Elab.async false

private def offset (v : Nat) : Int :=
  [5,4,3,14,7,2,13,0,6,24,26,1,12,27,21,29][v]?.getD 0

private theorem allFour : ∀ v : Fin 16, ∀ k : Fin 4,
    base (offset v.val+↑k.val) = v.val.testBit k.val := by decide +kernel

theorem tooShort {x : Row} {j : Int} {w : Nat} (h : Ready x j w) (far : 19≤j)
    (silent : ¬heard x) (d : Detector) (len : d.pattern.length ≤ 4)
    (westSide : d.start+↑d.pattern.length ≤ 1) :
    ∃ t<137, d.fires (run x t) := by
  let bits (k : Nat) := d.pattern[k]?.getD false
  let v := pack bits 4
  let t := ((d.start-j-offset v)*11%137).toNat
  have lt : t<137 := by unfold t;omega
  have phase : (d.start-j-25*↑t-offset v)%137 = 0 := by
    unfold t
    omega
  have no : ¬detects x := fun e => silent
    ((exactSignal h far).mpr ((Motor.correct h far).mpr e))
  refine ⟨t,lt,?_⟩
  intro k
  have hk := k.isLt
  have l : k.val < 4 := by omega
  rw [untouched (j:=j) (fun i _ => h.head.rail i (by omega))
      (fun r _ e => no ⟨r,e⟩) _ (by omega),run_wall,wall]
  have table := allFour ⟨v,pack_lt _ _⟩ ⟨k.val,l⟩
  change base (offset v + ↑k.val) = v.testBit k.val at table
  have eq : base (d.start+↑k.val-(j+25*↑t)) = base (offset v + ↑k.val) := by
    unfold base
    rw [show (d.start+↑k.val-(j+25*↑t))%137=(offset v + ↑k.val)%137 by omega]
  rw [eq,table]
  simp [v,bits,pack_bit,l,List.getElem?_eq_getElem hk]

end Rule30.LampSteer
