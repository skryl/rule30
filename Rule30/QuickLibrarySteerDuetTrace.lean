import Rule30.QuickLibrarySteerDuetMotion

namespace Rule30.Quick.Seven.Library.Steer.Duet
open Packet Plan.Packed
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 2048
set_option maxRecDepth 9000

/-! For every tick retain the untouched prefix through one
site before the current record displacement. At each first crossing
also retain the high cells needed to distinguish the symbol. -/

def station (s : Bool) (t : Nat) :=
  if s then if t<9 then 0 else if t<20 then 1 else if t<31 then 2 else 3
  else if t<15 then 0 else if t<27 then 1 else if t<39 then 2 else if t<51 then 3 else 4

def reach (s : Bool) (t : Nat) :=
  ((if s then [0,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,4,4,4,4,4,4,5,6,6,6,7,8,9,9]
    else [0,1,1,1,1,2,2,2,3,4,4,4,5,6,7,8,8,8,9,9,9,10,11,12,13,13,13,14,15,16,16,16,16,16,
      16,17,18,18,18,19,20,21,21,21,22,22,22,22,22,23,23,23,23,23,23,23,23,23,23,23,23,23,
      23,23,23])[t]?).getD 0

def extra (s : Bool) (t : Nat) :=
  ((if s then [0,7,0,0,0,0,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,7,7,0,0,0,0,0,7,7,0,0,7,7,7,0]
    else [0,0,0,0,0,0,0,0,0,0,0,0,3,4,5,1,0,0,1,0,0,3,3,7,7,0,0,3,3,7,0,0,0,0,0,4,6,0,0,6,6,
      7,0,0,7,0,0,0,0,5])[t]?).getD 0

def prefixLen (s : Bool) (t : Nat) := 2*period s-t-reach s t
def amount (s : Bool) (t : Nat) := prefixLen s t + extra s t
def ideal (s : Bool) (t : Nat) := evolve (seed s) t

def test (s : Bool) (t : Nat) :=
  let i := station s t
  let a := data s i
  let d := t-start s i
  decide (i≤count s ∧ start s i≤t) &&
    a.2.all (fun z => Cone.test a.1 z d (amount s t) && agree (amount s t) (evolve z d) (ideal s t))

set_option maxHeartbeats 19000000 in
theorem trace_table : ∀s : Bool,∀t : Fin (period s),test s t.val=true := by
  decide +kernel

variable {x : Row} {j : Int} {s : Bool}

theorem Send.trace (h : Send x j s) (t : Nat) (l : t<period s) :
    Has (run x t) (j-↑(2*period s:Nat)+↑t) (amount s t) (ideal s t) := by
  have q := trace_table s ⟨t,l⟩
  simp only [test,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at q
  obtain ⟨z,v,w⟩ := h.chain _ q.1.1
  have a := q.2 z v
  have f := (Cone.sound w a.1).replace (Nat.le_refl _) a.2
  rw [←run_add,show start s (station s t)+(t-start s (station s t))=t by omega,
    show j-↑(2*period s:Nat)+↑(start s (station s t))+↑(t-start s (station s t):Nat)=
      j-↑(2*period s:Nat)+↑t by omega] at f
  exact f

end Rule30.Quick.Seven.Library.Steer.Duet
