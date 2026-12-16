import Rule30.TrackHeartbeatBound
import Rule30.CopperGuardForeverResult

namespace Rule30.TrackHeartbeat
open Ruler (frame)
set_option maxRecDepth 8192
set_option Elab.async false

/-! A family of two-counter installations. Only the forever
incrementing controls must have a repeating diagnostic column. -/

open Copper.GuardForever (away start never)
open DoubleRelay.Bobbin

abbrev Program (n : Nat) := Fin n → Two.Instr (Fin n)
abbrev Config (n : Nat) := Two.Config (Fin n)

structure Family where
  seed : Row
  age : {n : Nat} → Program n → Config n → Nat
  row : {n : Nat} → Program n → Config n → Row
  same : ∀{n : Nat} (q : Program n) (s : Config n), row q s=frame seed (age q s)
  grows : ∀m,m≤age away (start m)

namespace Family
variable (L : Family)

def dates (m : Nat) := L.age away (start m)
def solves (test : Row → Bool) :=
  ∀{n : Nat} (q : Program n) (s : Config n),
    Occurs test (L.row q s) ↔ Halts (Two.step q) (Two.stopped q) s

def controls (i : Int) (p t : Nat → Nat) :=
  ∀n, Beat (L.row away (start n)) i (p n) (t n)

def check (i b : Int) (p t : Nat → Nat) (test : Row → Bool)
    {n : Nat} (q : Program n) (s : Config n) :=
  scan test (L.row q s) (bound L.dates i b (L.age q s) p t)

theorem reduces {i b : Int} {p t : Nat → Nat} {test : Row → Bool}
    (h : ∀m,0<p m) (f : L.controls i p t) (g : Uses test b) (e : L.solves test)
    {n : Nat} (q : Program n) (s : Config n) :
    L.check i b p t test q s=true ↔ Halts (Two.step q) (Two.stopped q) s := by
  have u (m : Nat) : Beat (frame L.seed (L.dates m)) i (p m) (t m) := by
    rw [dates,←L.same]
    exact f m
  rw [check,←e q s,L.same]
  exact bounded L.grows h u g _

theorem missed {i : Int} {p : Nat} (h : 0<p) (e : L.solves (breakAt i p))
    {n : Nat} (q : Program n) (s : Config n) :
    L.check i i (fun _ => p) (fun _ => 0) (breakAt i p) q s=true ↔
      Halts (Two.step q) (Two.stopped q) s := by
  apply L.reduces (fun _ => h) _ (checks i p) e
  intro m
  apply Classical.byContradiction
  intro v
  exact never m ((e _ _).mp ((broken i p _).mpr v))

end Family

end Rule30.TrackHeartbeat
