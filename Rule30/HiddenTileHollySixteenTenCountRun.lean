import Rule30.HiddenTileHollySixteenTenCount
import Rule30.HiddenTileHollySixteenTenEcho

/-! A repeated countdown instruction. Empty is absorbing. The
whole remaining supply returns to the west on every visit. -/
namespace Rule30.HiddenTile.Holly.Home.Sixteen.Ten.Count
open Routing.Op (LeftEq)
open Fir (view)

def turn (y : Row) := Launch (arm 1070 (receiver y))
def visits : Nat → Row
  | 0 => fun _ => false
  | n+1 => turn (visits n)

def position (i : State) : Nat → State
  | 0 => i
  | n+1 => arrive (position i n)

def supply : Row := fun j =>
  if j<0 then visits ((-j).toNat/period+1) j else false

def deadline (i : State) : Nat := [0,1,1,2,2,4,3,0,0,2][i.val]!
def stops (i : State) := i≠7 ∧ i≠8

variable {x y : Row} {i : State} {j : Int}

theorem launched (g : Present x (turn y) i) :
    Launched (start x) 1070 i (receiver y) := by
  have h := launch (y:=arm 1070 (receiver y)) g
  exact ⟨by decide,h⟩

theorem returned (g : Present x (turn y) i) :
    Present (run x period) y (arrive i) := by
  have e := (launched g).receive
  rw [←Ten.elapsed]
  exact landed ⟨e.1,e.2⟩

theorem same (l : j<0)
    (h : ∀k,j+13263≤k → k<0 → x k=y k) :
    turn x j=turn y j := by
  rw [turn,turn,Launch,Launch]
  apply Home.batchSame send outgoing l
  intro w p _
  change j+19*↑(1:Nat)≤w at p
  rw [cold,cold]
  split
  · apply Birch.sameUnder _ _ _ _ (by omega)
    intro t a b
    rw [view,view]
    apply armSame 1070
    intro u c d
    apply Home.batchSame land safe d
    intro v e g
    change u+19*↑(1:Nat)≤v at e
    apply blockSame 18 g
    intro k r s
    exact h _ (by omega) s
  rfl

theorem stabilized (n m : Nat) (j : Int) (l : j<0)
    (a : -j≤13263*↑n) (b : -j≤13263*↑m) : visits n j=visits m j := by
  induction n generalizing m j with
  | zero => omega
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [visits,visits]
      apply same l
      intro t p q
      exact ih _ _ q (by omega) (by omega)

theorem installed : LeftEq supply (turn supply) := by
  intro j l
  rw [supply,if_pos l,visits]
  apply same l
  intro u a b
  rw [supply,if_pos b]
  exact stabilized _ _ _ b (by unfold period;omega) (by unfold period;omega)

theorem running (g : Present x supply i) (k : Nat) :
    Present (run x (period*k)) supply (position i k) := by
  induction k with
  | zero => exact g
  | succ k ih =>
    rw [Nat.mul_succ,run_add,position]
    exact returned ⟨ih.base.trans installed,ih.word⟩

theorem ready (g : Present x supply i) (k : Nat) :
    Present (run x (period*k)) (turn supply) (position i k) :=
  ⟨(running g k).base.trans installed,(running g k).word⟩

theorem stable (i : State) (k : Nat) (l : 4≤k) : position i k=position i 4 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le l
  clear l
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Nat.add_succ,position,ih]
    exact (by decide +kernel : ∀v : State,arrive (position v 4)=position v 4) i

theorem empty (i : State) (k : Nat) :
    position i k=0 ↔ stops i ∧ deadline i≤k := by
  have tab : ∀v : State,∀u : Fin 5,position v u.val=0 ↔ v≠7 ∧ v≠8 ∧ deadline v≤u.val := by
    decide +kernel
  by_cases a : k≤4
  · simpa only [stops,and_assoc] using tab i ⟨k,by omega⟩
  have b : deadline i≤4 := by decide +revert +kernel
  rw [stable i k (by omega)]
  have t := tab i 4
  change position i 4=0 ↔ _ at t
  simpa only [stops,and_assoc,show (4:Fin 5).val=(4:Nat) by rfl,
    iff_true_intro b,iff_true_intro (show deadline i≤k by omega)] using t

end Rule30.HiddenTile.Holly.Home.Sixteen.Ten.Count
