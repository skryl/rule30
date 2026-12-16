import Rule30.ForwardLoomBraidCascadeAssign

/-! On the window 00010 the three first results naturally read 011.
Overwriting the three sites independently gives a nonlinear truth table
at the second output. It is not Rule 110 under arbitrary assignments. -/
namespace Rule30.ForwardLoom.Braid.Cascade
open Routing.Op (LeftEq)
open Packet (Has)

def stageOne (u : Bool) := if u then 30864 else 16528
def stageTwo (u v : Bool) := if v then (if u then 22537 else 6153) else 30217
def stageThree (v w s : Bool) :=
  (if w then 10129 else if v then 401 else 16785 : Nat) ^^^ s.toNat
def result (u v w : Bool) := (u || !v) ^^ w

set_option maxHeartbeats 3000000

theorem one : ∀b u : Bool,∀z : Fin 16,
    test true (if b then 145 else 16529) u false u (stageOne u) z.val=true := by
  decide +kernel

theorem two : ∀u v : Bool,∀z : Fin 16,
    test false (stageOne u) v true (u ^^ v) (stageTwo u v) z.val=true := by
  decide +kernel

theorem three : ∀u v w s : Bool,∀z : Fin 16,
    test s (stageTwo u v) w true (result u v w) (stageThree v w s) z.val=true := by
  decide +kernel

def Ready (x : Row) := ∃b : Bool,Has x 0 15 (if b then 145 else 16529)
def fired (x : Row) (u v w : Bool) := force (force (force x u) v) w

theorem fire {x y z g : Row} {s : Bool}
    (l : LeftEq x (instruction true y)) (j : LeftEq y (instruction false z))
    (k : LeftEq z (instruction s g)) (h : Ready x) (u v w : Bool) :
    run x 9 1=false ∧ run (force x u) 9 1=true ∧ run (force (force x u) v) 9 1=true ∧
    fired x u v w 15=result u v w ∧ LeftEq (fired x u v w) g ∧
      Has (fired x u v w) 0 15 (stageThree v w s) := by
  obtain ⟨b,h⟩ := h
  obtain ⟨a,_,f,t⟩ := assign l h u (one b u)
  obtain ⟨c,_,p,r⟩ := assign (f.trans j) t v (two u v)
  obtain ⟨d,o,q,m⟩ := assign (p.trans k) r w (three u v w s)
  exact ⟨a,c,d,o,q,m⟩

theorem sensitive :
    result false true true=true ∧ result true true true=false ∧
    result false false true=false ∧ result false true false=false := by decide +kernel

theorem differs : result false false false≠Scan.rule110 false false false := by decide +kernel

end Rule30.ForwardLoom.Braid.Cascade
