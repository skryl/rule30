import Rule30.QueueVetoTracePath

/-! Optional laboratory interventions. At each gate a physical cell
is written twice, at offsets 2 and 9. Either write can be toggled
independently. The empty protocol is ordinary Rule 30. -/
namespace Rule30.QueueVeto.Frontier.Trace
open Rotor.Front.Pair.Compass hiding bit
open Queue.Tower.Sentry.Canal hiding first
open Queue.Fast (Clock Top)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body parse State Move)
open Ruler (frame)
open Pulse (Word)
open Copper.Pad (program first second)
open CyclicScan
open Parity (bit odd total)
open Repetition
open Duet (change repeatAt)

abbrev Edits := List (Bool × Bool)

def score : Edits → Bool
  | [] => false
  | (a,b)::u => a ^^ b ^^ score u

def cycle (x : Row) (j : Int) : Edits → Nat → Row
  | [], t => run x t
  | (a,b)::u, t =>
    if t<2 then run x t else
    if t<9 then run (change (run x 2) (j-7) a) (t-2) else
    cycle (repeatAt x (j-7) a b) (j-7) u (t-9)

variable (x : Row) (j : Int)

theorem zero (u : Edits) : cycle x j u 0=x := by
  cases u <;> simp [cycle,run]

theorem onward (u : Edits) (t : Nat) :
    cycle x j u (9*u.length+t)=run (cycle x j u (9*u.length)) t := by
  induction u generalizing x j with
  | nil => simp [cycle,run]
  | cons p u ih =>
    rcases p with ⟨a,b⟩
    rw [List.length_cons,cycle,cycle,if_neg (by omega),if_neg (by omega),
      if_neg (by omega),if_neg (by omega),
      show 9*(u.length+1)+t-9=9*u.length+t by omega,
      show 9*(u.length+1)-9=9*u.length by omega,ih]

theorem idle (n t : Nat) :
    cycle x j (List.replicate n (false,false)) t=run x t := by
  induction n generalizing x j t with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,cycle]
    split
    · rfl
    split
    · change run (run x 2) (t-2)=_
      rw [←run_add,Nat.add_sub_of_le (by omega)]
    rw [ih]
    change run (run (run x 2) 7) (t-9)=_
    rw [←run_add,←run_add,show 2+(7+(t-9))=t by omega]

theorem clear (u : Edits) (t : Nat) (i : Int) (l : i<j-↑t-5) :
    cycle x j u t i=run x t i := by
  induction u generalizing x j t i with
  | nil => rfl
  | cons p u ih =>
    rcases p with ⟨a,b⟩
    have m (r : Nat) (v : 2≤r) (k : Int) (g : k<j-↑r-5) :
        run (change (run x 2) (j-7) a) (r-2) k=run x r k := by
      conv => rhs;rw [show r=2+(r-2) by omega,run_add]
      exact light_cone (fun d _ f => change.other _ _ _ (by omega))
    rw [cycle]
    split
    · rfl
    split
    · exact m _ (by omega) i l
    rw [ih _ _ _ _ (by omega)]
    conv => rhs;rw [show t=9+(t-9) by omega,run_add]
    apply light_cone
    intro k _ f
    rw [repeatAt,change.other _ _ _ (by omega)]
    exact m 9 (by omega) k (by omega)

end Rule30.QueueVeto.Frontier.Trace
