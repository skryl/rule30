import Rule30.CopperIssued

/-! A limit of scheduled placement. At the selected launch, all
tails with the same head give the identical physical row. Their
different lower calibrations still distinguish the model states. -/
namespace Rule30.Copper
open Rotor.Front.Pair.Compass
open Pulse (Word)
open CTS (Program)
open Ruler (frame)

theorem recoverWest {x y : Row} {r : Int} {T : Nat}
    (h : ∀ i≥r, x i=y i) (a : ∀ i<r, frame x T i=frame y T i) : x=y := by
  have b (n : Nat) : ∀ i≥r-↑n, x i=y i := by
    induction n with
    | zero => simpa using h
    | succ n ih =>
      intro i l
      by_cases u : r-↑n≤i
      · exact ih _ u
      by_cases e : x i=y i
      · exact e
      have v : Rightmost x y i := ⟨e,fun k k1 => ih k (by omega)⟩
      exact False.elim ((Ruler.front v T).1 (a _ (by omega)))
  funext i
  exact b (r-i).toNat i (by omega)

variable (p : Program) (j : Nat) (b : Bool)

theorem known (u : Word) (i : Int) (h : (Queue.panel p).tap (j+1)≤i) :
    installed p j b u i=(Queue.panel p).deck j [b] i := by
  let q := Queue.panel p
  rw [kept p j b u i h,Queue.Panel.deck,Queue.Panel.deck,
    show b::u=[b]++u from rfl,Queue.added,Nat.add_comm]
  exact q.periodic _ _ _ i (Int.lt_of_lt_of_le
    (q.decreasing (show j+1<Queue.limit j [b] by simp [Queue.limit])) h)

theorem westSet (u : Word) (i : Int) (h : i<(Queue.panel p).tap (j+1)) :
    frame (installed p j b u) (date p j) i=
      Coupler.install ((Queue.panel p).tap (j+1)-31) true i := by
  let t := (Queue.panel p).P*Queue.launch j (b::u)
  change frame (frame (device p j b u).u t) _ _=_
  rw [←Ruler.add]
  exact lower _ _ _ _ _ h

theorem identical (u v : Word) : installed p j b u=installed p j b v :=
  recoverWest (T:=date p j) (r:=(Queue.panel p).tap (j+1))
    (fun i h => (known p j b u i h).trans (known p j b v i h).symm)
    (fun i h => (westSet p j b u i h).trans (westSet p j b v i h).symm)

end Rule30.Copper
