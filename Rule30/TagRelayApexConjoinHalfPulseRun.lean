import Rule30.TagRelayApexConjoinHalfPulse

/-! One column admits two pulse times, three ticks apart.
The early pulse exchanges two distinct live queue cycles. The late
pulse sends one of these to the other and the other to exhaustion. -/
namespace Rule30.TagRelay.Apex.Conjoin.Half.Pulse
open HiddenTile.Holly.Home.Sixteen (Ready orbit phase)
open HiddenTile.Fir (view view_run)
open Recurrent (toggle)

set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

def val (s : Bool) : Value := if s then 1 else 0
def receive (x : Row) (s : Bool) :=
  ∃z, Prepared z (root (val s)) ∧ run z 118228=x

def deliver (x : Row) (a b : Bool) := change (run (change x 76 a) 3) 76 b
def branch (s a b : Bool) : Value :=
  if s ^^ a then if b then 0 else 1 else if b then 2 else 0

def arrive (x : Row) (a b : Bool) := run (deliver x a b) 161
def repeatRow (x : Row) (a b : Bool) := run (deliver x a b) 169669

variable {x : Row} {s : Bool}

theorem live (h : receive x s) : Socket x (val s) := by
  obtain ⟨z,g,rfl⟩ := h
  exact socket g

theorem beginRun (east : Row) (a b : Bool) (g : (a && b)=false) :
    receive (run (board east a b) 288134) (a ^^ b) := by
  have p := periodic (armed east a b)
  rw [show turn (entry a b)=root (val (a ^^ b)) by
    cases a <;> cases b <;> first | contradiction | rfl] at p
  refine ⟨_,p,?_⟩
  rw [←run_add,←run_add]

theorem inhibit_return (h : receive x s) : Installed (run (both x) 161) 0 := by
  obtain ⟨z,g,rfl⟩ := h
  have e : Ready (run z 101614) (Key6.finish.issue 1 (control 7)) (src (val s)) := ready g 6
  have p := HiddenTile.Holly.Home.Sixteen.Ready.after (k:=1) (y:=control 7) (inhibit e)
  have v (w : Row) : orbit (view (run w 145) 7) 1=run w 161 := by
    funext j
    rw [orbit,view_run,←run_add,view,view]
    congr 1 <;> omega
  rw [v,←run_add] at p
  exact p

theorem second_sample (g : receive x s) (a : Bool) :
    run (change x 76 a) 3 75=(s ^^ a) ∧ run (change x 76 a) 3 76=false := by
  have p : x 76=low (val s) ∧ x 77=high (val s) := pair (live g).1
  have v := pairAgain (live g).1 (val (s ^^ a))
  cases s <;> cases a <;> simpa [paint,p.1,p.2,high,low,val,change] using v

private theorem compared (g : receive x s) (a b : Bool) :
    deliver x a b=if (s ^^ a) && b then both x else write x (branch s a b) := by
  have p : x 76=low (val s) ∧ x 77=high (val s) := pair (live g).1
  have v := (second_sample g a).2
  cases s <;> cases a <;> cases b <;>
    simp [paint,write,p.1,p.2,branch,high,low,val,change,both,deliver] at v ⊢ <;>
    simp [v]

theorem dispatch (g : receive x s) (a b : Bool) :
    Installed (arrive x a b) (branch s a b) := by
  rw [arrive,compared g]
  split
  · rename_i e
    have c : ∀s a b : Bool,((s ^^ a) && b)=true → branch s a b=0 := by decide +kernel
    rw [c s a b e]
    exact inhibit_return g
  exact (live g).2 _

theorem again (g : receive x s) (a b : Bool) (c : high (branch s a b)=false) :
    receive (repeatRow x a b) (low (branch s a b)) := by
  have p := resumed (dispatch g a b)
  have v : ∀i : Value,high i=false → turn (root i)=root (val (low i)) := by decide +kernel
  rw [v _ c] at p
  refine ⟨_,p,?_⟩
  rw [resume,arrive,←run_add,←run_add]
  rfl

theorem untouched (h : receive x s) (n : Nat) : receive (run x (169672*n)) s := by
  induction n with
  | zero => exact h
  | succ n ih =>
    have e := again ih false false (by cases s <;> rfl)
    rw [repeatRow,show low (branch s false false)=s by cases s <;> rfl] at e
    change receive (run (run (run x (169672*n)) 3) 169669) s at e
    rw [←run_add,←run_add] at e
    rw [Nat.mul_succ]
    exact e

theorem early (h : receive x s) : receive (run (toggle x 76) 169672) (!s) := by
  have e := again h true false (by cases s <;> rfl)
  rw [repeatRow,show low (branch s true false)=(!s) by cases s <;> rfl] at e
  change receive (run (run (toggle x 76) 3) 169669) (!s) at e
  rw [←run_add] at e
  exact e

theorem late (h : receive x s) :
    Installed (run (toggle (run x 3) 76) 161) (if s then 0 else 2) := by
  rw [show (if s then (0:Value) else 2)=branch s false true by cases s <;> rfl]
  exact dispatch h false true

theorem later (h : receive x true) : receive (run (toggle (run x 3) 76) 169669) false :=
  again h false true (by rfl)

theorem last (h : receive x false) (dense : Bool) (t : Nat) :
    Beacon.found false dense (run (toggle (run x 3) 76) 51441) t ↔
      ∃n,2≤n ∧ t=clock n+2109 := by
  have p := alarm (late h) dense t
  rw [resume,←run_add,show high (if false then (0:Value) else 2)=true by rfl] at p
  exact p.trans (by simp)

end Rule30.TagRelay.Apex.Conjoin.Half.Pulse
