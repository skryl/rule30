import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinWrites

/-! On all original inputs the result of the remote operation
determines the next permanent tap, as well as recurring raw
writes on the same orbit. Only the initial cells through 58287
are prescribed. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin
open Carrier (ray Agree)
open Clock (Root Tap)
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

theorem single (x : Row) (h : Agree 58286 x (tape low)) :
    Tap x 16 (dest (x 58287)) := by
  have b : Root (tape low) := root _ (by decide +kernel)
  have a : Root x := ⟨fun j l => (h _ (by omega)).trans (b.blank j l),
    (h _ (by decide)).trans b.high⟩
  have g : ray x (16*0)=x := by funext j;simp [ray,Rule30.run]
  have e := current a 0 (by rw [g];exact h)
  rwa [g] at e

theorem gate (a b c d : Bool) :
    let x := input a b c d
    ray x 2541 58287=nor c d ∧
    ray x 2542 58287=(b ^^ (a || nor c d)) ∧
    ray x 2544 58287=(nor a b && nor c d) ∧
    ray x 7056 58287=ray x 2544 58287 := by
  have h := prepared a b c d
  obtain ⟨p,q⟩ := recorded a b c d
  refine ⟨(old a b c d).trans h.east,?_,?_,q.trans p.symm⟩
  · exact (arrive a b c d).2.2.trans (congrArg (fun z => b ^^ (a || z)) h.east)
  exact p.trans (by rw [h.west,h.east])

variable {x : Row} {a b c d : Bool}

theorem position (h : Agree 58287 x (input a b c d)) :
    Tap x 16 (dest (ray x 2544 58287)) := by
  have m := (prepared a b c d).marker
  have u : Root x := ⟨fun j l => (h _ (by omega)).trans (m.blank j l),
    (h _ (by decide)).trans m.high⟩
  have r : Agree 58286 (ray x 7056) (tape low) :=
    fun j z => (h.after 7056 _ (by omega)).trans (restored a b c d _ z)
  have p : ray x 7056 58287=ray x 2544 58287 :=
    (h.after 7056 _ (by decide)).trans
      ((gate a b c d).2.2.2.trans (h.after 2544 _ (by decide)).symm)
  have t : Tap x 16 (dest (ray x 7056 58287)) := current u 441 r
  rwa [p] at t

theorem chosen (a b c d : Bool) :
    Tap (input a b c d) 16 (dest (nor a b && nor c d)) := by
  have h := position (x:=input a b c d) (a:=a) (b:=b) (c:=c) (d:=d) (fun _ _ => rfl)
  rwa [(gate a b c d).2.2.1] at h

theorem continuation (h : Agree 58287 x (input a b c d)) (r : Nat) :
    Valid (ray x 7056) (nor a b && nor c d) r := by
  let q := nor a b && nor c d
  have e : Agree 58287 (ray x 7056) (tape (ref q)) := by
    intro j l
    rw [h.after 7056 _ l]
    by_cases z : j=58287
    · subst j
      have u := gate a b c d
      exact u.2.2.2.trans (u.2.2.1.trans (targetBit q).symm)
    exact (restored a b c d _ (by omega)).trans (samePrefix q _ (by omega))
  exact ⟨fun t _ _ => e.after t _ (by decide),fun t _ _ => e.after t _ (by decide)⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin
