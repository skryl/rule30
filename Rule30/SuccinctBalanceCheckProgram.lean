import Rule30.SuccinctBalanceCheckInstall
import Rule30.SuccinctBalanceCheckCost

/-! Three literal data pins and an arbitrary nested repetition word. The physical patch itself has a linear-size repetition code. The ordinary orbit chooses between two updates of the last bit. -/
namespace Rule30.Succinct.Charge.Check.Compact
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5300

attribute [local irreducible] Rule30.run WriteChain.Switch.Register.right

def code (v : Word) (a b e : Bool) := a :: b :: e :: v.code

def machine : Loader where
  left := blank
  right := eastSide
  compile
    | a::b::e::xs =>
      match Word.decode xs with
      | some v => install v false true a b (!e)
      | none => ⟨0,.lit []⟩
    | _ => ⟨0,.lit []⟩

theorem compiled (v : Word) (a b e : Bool) :
    machine.compile (code v a b e)=install v false true a b (!e) := by
  simp only [code,machine,Word.roundtrip]

theorem bounded (v : Word) (a b e : Bool) :
    (machine.compile (code v a b e)).body.code.length≤62207*(code v a b e).length := by
  rw [compiled,code,List.length_cons,List.length_cons,List.length_cons]
  exact Nat.le_trans (wire v false true a b (!e)) (by omega)

theorem installed (v : Word) (a b e : Bool) :
    machine.explicit.row (code v a b e)=board (input v) false true a b (!e) := by
  rw [←Loader.equal,Loader.install,compiled]
  exact physically _ _ _ _ _ _

theorem runProgram (v : Word) (a b e : Bool) :
    let x := machine.explicit.row (code v a b e)
    let t := tick (29*v.width)
    let z := trigger v.expand
    (∀j,j<loops (29*v.width) → reply x j=(!(e ^^ b))) ∧
    WriteChain.Switch.Register.right x t (-2049)=z ∧
    WriteChain.Switch.Register.right x t (-2048)=(a ^^ !z) ∧
    WriteChain.Switch.Register.right x (t+1) (-2050)=(a && !z) ∧
    run x (t+2) (-2052+↑(t+2:Nat))=(e ^^ (if z then a else (a && b))) := by
  have h := execute (input v) a b e
  have f : (input v).length=29*v.width := by rw [input,length,Word.length]
  have u : trigger (input v)=trigger v.expand := by rw [input,trigger,weight,trigger]
  rw [installed]
  simp only [f,u] at h
  exact h

end Rule30.Succinct.Charge.Check.Compact
