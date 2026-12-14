import Rule30.PacketTraverse

/-!
Exact transport through a finite program and an arbitrary residual
tape. The transformed residual is independent of all past choices
until the final scan changes a single section key.
-/
namespace Rule30.Diagonal.Packets
open Sections GrowingWord
open Forward (Op act)

def payload : List Op → List Digit
  | [] => []
  | c::cs => command c ++ payload cs

def execute : List Op → Bool → Bool
  | [], x => x
  | c::cs, x => execute cs (act c x)

def flow (u : Tape) : Nat → Tape
  | 0 => u
  | k+1 => flow (transport u) k

theorem flow_back (u : Tape) (k : Nat) : flow u (k+1) = transport (flow u k) := by
  induction k generalizing u with
  | zero => rfl
  | succ k ih => rw [flow,ih (transport u)];rfl

theorem payload_len (cs : List Op) : (payload cs).length = 228 * cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [payload,List.length_append,length,ih,List.length_cons,Nat.mul_succ,Nat.add_comm]

theorem commutes (cs : List Op) (u : Tape) :
    transport (append (payload cs) u) = append (payload cs) (transport u) := by
  induction cs with
  | nil => rfl
  | cons c cs ih => rw [payload,append_join,commute,ih,append_join]

theorem altered (c : Op) (x : Bool) (t : Tape) :
    updateTail x (append (command c) t) = append (block x c) t := by
  have h (j : Nat) (lt : j<228) : append (command c) t j = letter c j := by
    rw [inside _ _ _ (by rw [length];exact lt)]
    simp only [command,List.getElem_ofFn]
  have a : append (command c) t 0 = three := (h 0 (by decide)).trans (commands c).1
  have g (i : Nat) : updateTail x (append (command c) t) i =
      if i=0 then (true,x) else append (command c) t i := by
    cases x with
    | false => exact lower_three a i
    | true =>
      cases i with
      | zero => exact a
      | succ i => rfl
  funext i
  rw [g]
  by_cases lt : i<228
  · rw [h i lt,inside _ _ _ (by rw [block_size];exact lt)]
    have e := pick_block x c lt
    rw [pick,List.getElem?_eq_getElem (by rw [block_size];exact lt),Option.getD_some] at e
    exact e.symm
  rw [if_neg (by omega)]
  have b := beyond (command c) t (i-228)
  have d := beyond (block x c) t (i-228)
  rw [length,show 228+(i-228)=i by omega] at b
  rw [block_size,show 228+(i-228)=i by omega] at d
  exact b.trans d.symm

end Rule30.Diagonal.Packets
