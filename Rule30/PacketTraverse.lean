import Rule30.PacketTransport

/-!
The unread transport synchronizes on each of the four code words.
After each such word the action on an arbitrary suffix is exactly
the original action, independently of which word was just traversed.
-/
namespace Rule30.Diagonal.Packets
open Sections GrowingWord
open Forward (Op)

def through (p : List Digit) : List Key → List Digit × List Key
  | [] => (p,[])
  | k::ks =>
    let r := through p ks
    (write (digit k) r.1,classify (last (digit k) r.1) :: r.2)

theorem classify_digit (k : Key) : classify (digit k) = k := by cases k <;> rfl

theorem split (p : List Digit) (ks : List Key) (u : Tape) :
    applyKeys ks (append p u) =
      append (through p ks).1 (applyKeys (through p ks).2 u) := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    rw [applyKeys,ih,through]
    have e (v : Tape) : enc k v = scan (digit k) v := by
      rw [scan,classify_digit]
    rw [e,GrowingWord.split]
    rfl

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def loop12 := schedule true 12

private theorem check (c : Op) :
    through (command c) loop12 = (command c,loop12) := by
  decide +revert +kernel

theorem basic (c : Op) (u : Tape) :
    applyKeys loop12 (append (command c) u) =
      append (command c) (applyKeys loop12 u) := by
  rw [split,check]

def times (p : List Key) : Nat → List Key
  | 0 => []
  | n+1 => p ++ times p n

theorem join_keys (a b : List Key) (u : Tape) :
    applyKeys (a++b) u = applyKeys a (applyKeys b u) := by
  induction a with
  | nil => rfl
  | cons k ks ih => rw [List.cons_append,applyKeys,ih,applyKeys]

theorem seven : schedule true 84 = times loop12 7 := by decide +kernel

theorem commute (c : Op) (u : Tape) :
    transport (append (command c) u) = append (command c) (transport u) := by
  rw [transport,seven]
  generalize 7 = n
  induction n with
  | zero => rfl
  | succ n ih => rw [times,join_keys,ih,basic,join_keys]

end Rule30.Diagonal.Packets
