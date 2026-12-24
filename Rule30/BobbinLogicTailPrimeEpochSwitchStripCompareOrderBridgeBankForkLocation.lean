import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkPins

/-! At tick 33 the low branch finishes transferring its first
data distinction to ray 29. Both addresses are permanent. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork
open Carrier (ray Agree)
open Clock (Returns)

def address (q : Bool) : Int := if q then 8 else 29

theorem far (u : Nat) (l : 33≤u) : Address (input false false) (input false true) u 29 := by
  have a : word (code false false) 33 29=word (code false true) 33 29 := by decide +kernel
  have b : ray (input false false) 33 29≠ray (input false true) 33 29 := by
    rw [input,input,show (29:Int)=↑(29:Nat) by rfl,atRay,atRay]
    decide +kernel
  have c (r : Bool) : Returns (input false r) 29 33 8 := by
    have e : word (code false r) (33+8) 30=word (code false r) 33 30 := by
      cases r <;> decide +kernel
    exact returns e
  exact permanent ⟨same a,b⟩ (c false) (c true) (by decide) l

theorem exactDelay (u : Nat) :
    Address (input false false) (input false true) u 29 ↔ 33≤u := by
  refine ⟨?_,far u⟩
  intro g
  have b : ray (input false false) 32 28≠ray (input false true) 32 28 := by
    rw [input,input,show (28:Int)=↑(28:Nat) by rfl,atRay,atRay]
    decide +kernel
  by_cases a : u≤32
  · exact False.elim (b (common g.1 a _ (by decide)))
  omega

theorem controlled (q : Bool) (u : Nat) (l : 33≤u) :
    Address (input q false) (input q true) u (address q) := by
  cases q
  · exact far u l
  exact near u

theorem located (q : Bool) (u : Nat) (l : 33≤u) (j : Int) :
    Address (input q false) (input q true) u j ↔ j=address q :=
  ⟨fun g => unique g (controlled q u l),by rintro rfl;exact controlled q u l⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork
