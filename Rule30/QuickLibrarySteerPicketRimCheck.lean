import Rule30.QuickLibrarySteerPicketRimTable

namespace Rule30.Quick.Seven.Library.Steer.Picket.Rim
open Vault Packet Plan.Packed
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 2048
set_option maxRecDepth 12000

/-! Locate the first discrepancy in the next row. Until one
appears, count matched cells. Afterwards read its height tree. -/

inductive Scan where
  | seek (d : Nat)
  | found (d : Nat) (a : Tree)

open Scan Tree

def advance (t : Nat) (i : Int) (b : Bool) : Scan → Scan
  | seek d =>
    if b=bg t i then seek (d+1) else found d (profile t i)
  | found d a => found d (next a b)

def limit (n : Nat) : Scan → Bool
  | seek _ => false
  | found d a => decide (d+cap a≤n)

def check (t : Nat) : Tree → Scan → Int → Bool → Bool → Bool
  | leaf n,s,i,l,c =>
    limit (n+1) (if c then advance t i (!l) s else s)
  | node _ a b,s,i,l,c =>
    check t a (advance t i (localRule l c false) s) (i+1) c false &&
    check t b (advance t i (localRule l c true) s) (i+1) c true

def test (t : Nat) (i : Int) :=
  let l := bg t (i-1)
  let c := !bg t i
  let a := localRule (bg t (i-2)) l c
  check (t+1) (profile t i) (advance (t+1) (i-1) a (seek 0)) i l c

set_option maxHeartbeats 90000000

theorem certified : ∀t : Fin 4,∀j : Fin 7, test t.val j.val=true := by
  decide +kernel

end Rule30.Quick.Seven.Library.Steer.Picket.Rim
