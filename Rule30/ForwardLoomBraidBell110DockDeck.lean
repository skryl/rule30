import Rule30.ForwardLoomBraidBell110DockTurn

namespace Rule30.ForwardLoom.Braid.Bell110Dock
open Pulse110 (Phase Holds stored)
open Bell110 (Ready lap)
open Rule30.HiddenTile
open Rule30.HiddenTile.Holly (Value entry data width)
open Routing.Op (LeftEq readied)

open Holly.Home (issue Launch send outgoing batchSame cold armSame land incoming loadSame control)
open Holly (operations)
theorem issueSame {x y : Row} {i : Int} (f : Holly.Map) (l : i<0)
    (h : ∀k,i+69834≤k → k<0 → x k=y k) :
    issue 5785 f x i=issue 5785 f y i := by
  rw [issue,issue,Launch,Launch]
  apply batchSame send outgoing l
  intro j p _
  change i+19*↑(25:Nat)≤j at p
  rw [cold,cold]
  split
  · apply Birch.sameUnder _ _ _ _ (by omega)
    intro t a b
    rw [Fir.view,Fir.view]
    apply armSame 5785
    intro u c d
    apply batchSame land incoming d
    intro v e g
    change u+19*↑(7:Nat)≤v at e
    apply loadSame (operations (control f)) g
    rw [operations.cost]
    intro k r s
    exact h _ (by omega) s
  rfl

theorem turnSame {x y : Row} {i : Int} (f : Map) (l : i<0)
    (h : ∀k,i+69936≤k → k<0 → x k=y k) :
    turn f x i=turn f y i := by
  apply Twig.opSame Bell110.safeSend l
  intro a p q
  apply Twig.opSame Bell110.safeReceive q
  intro b r s
  apply Twig.opSame safeOut s
  intro c t u
  apply issueSame (lift f) u
  intro d v w
  apply Twig.opSame safeIn w
  intro e z g
  change i+↑(26:Nat)≤a at p
  change a+↑(31:Nat)≤b at r
  change b+↑(28:Nat)≤c at t
  change d+↑(17:Nat)≤e at z
  exact h _ (by omega) g

abbrev Feed := Nat → Map

def build (f : Feed) (n : Nat) : Nat → Row
  | 0 => fun _ => false
  | k+1 => turn (f n) (build f (n+1) k)

def supply (f : Feed) (n : Nat) : Row := fun j =>
  if j<0 then build f n ((-j).toNat/69936+1) j else false

theorem stable (f : Feed) (n u v : Nat) (j : Int)
    (l : j<0) (a : -j≤69936*↑u) (b : -j≤69936*↑v) :
    build f n u j=build f n v j := by
  induction u generalizing n v j with
  | zero => omega
  | succ u ih =>
    cases v with
    | zero => omega
    | succ v =>
      rw [build,build]
      apply turnSame _ l
      intro k p q
      exact ih _ _ k q (by omega) (by omega)

theorem installed (f : Feed) (n : Nat) : LeftEq (supply f n) (turn (f n) (supply f (n+1))) := by
  intro i hi
  rw [supply,if_pos hi,build]
  apply turnSame _ hi
  intro k l q
  rw [supply,if_pos q]
  exact stable _ _ _ _ _ q (by omega) (by omega)

end Rule30.ForwardLoom.Braid.Bell110Dock
