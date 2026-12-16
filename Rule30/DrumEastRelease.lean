import Rule30.DrumEastTable

/-! The eastern oscillator releases a literal cell into a westbound
ray. The physical coordinate system is shifted by 12 in this module. -/
namespace Rule30.DrumEast
open Packet Plan.Packed Routing.Op
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 4500000

def tape : Nat :=
  0x20473bf71d534b1680f3696ca3559af18bcc389af9a62316027836bc2198b23645f1745286fc049e84356a650d907d091411581704edcd0eaf0e62ea0997b6152e964f96d218ee8764c0e4390cc011debfd6d198fb6fc685b8da5ea8e0d4ca7af7a45

def west : Row := fun i => tape.testBit (i+787).toNat

def cone (c : Fin 4) := join 1 787 tape (cell c)
def first (c : Fin 4) := evolve (cone c) 153

theorem checks : ∀ c, agree 786 (first c) (first 0)=true ∧
    (first c).testBit 786=out c ∧ (evolve (first c) 393).testBit 0=out c :=
  by decide +kernel

theorem launch {x : Row} {c : Fin 4} (h : LeftEq x west) (d : Has x 0 524 (cell c)) :
    Has (run x 153) (-634) 786 (first 0) ∧ run x 153 152=out c ∧ run x 546 (-241)=out c := by
  have l : Has x (-787) 787 tape := by
    intro i hi
    rw [h _ (by omega),west,show (-787+(i:Int)+787).toNat=i by omega]
  have t : Has (run x 153) (-634) 787 (first c) :=
    (l.append d).after (m:=787) 153 (by decide)
  refine ⟨t.replace (by decide) (checks c).1,
    (t 786 (by decide)).symm.trans (checks c).2.1,?_⟩
  have a := t.after (m:=1) 393 (by decide)
  rw [← run_add] at a
  exact (a 0 (by decide)).symm.trans (checks c).2.2

end Rule30.DrumEast
