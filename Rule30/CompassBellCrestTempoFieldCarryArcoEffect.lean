import Rule30.CompassBellCrestTempoFieldCarryArcoScan

/-! The second datum survives either edit. Every later selector and every later wait changes. Every subsequent positive mark disappears. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Arco
open Pulse (Word)
open Recur
open Choral
open Rule30.HiddenTile
open Fir (view)
open Ruler (frame)
open Trill (Shape head moveAt)


variable {x : Row} {s e f : Bool} {k j : Nat}

theorem natural (h : Stable x s) (k : Nat) (l : j<3) :
    Read (run x) (30*k+slot j) (first s j) (second j) :=
  (pairs h k l).observed (ready h) l

theorem response (h : Stable x false) (g : e≠f) :
    Read (trace x e f) 0 true true ∧
    (∀t,seen (trace x e f) t ↔ seen (run x) t) ∧
    ∀k j,j<3 → 0<k ∨ 0<j →
      Read (trace x e f) (30*k+slot j) (first true j) (second j) := by
  have p : PairAt (trace x e f) 0 (slot 0) true true := firstRead h _ _
  refine ⟨p.observed (preserved h g) (by decide),?_,fun _ _ l b =>
    (switched h g l b).observed (preserved h g) l⟩
  intro t
  rw [show t=30*(t/30)+t%30 by omega,starts (preserved h g) _ (by omega),starts (ready h) _ (by omega)]

def key (r : Nat → Row) (t : Nat) := selector (point r t)
def waitFor (r : Nat → Row) (t : Nat) := delay (key r t)
def answer (r : Nat → Row) (t : Nat) :=
  point r (t+waitFor r t) (report (key r t))

theorem changes (h : Stable x false) (g : e≠f) (l : j<3) (b : 0<k ∨ 0<j) :
    let z := trace x e f
    let r := run x
    let t := 30*k+slot j
    key z t=(!key r t) ∧ waitFor z t≠waitFor r t ∧
      answer z t=false ∧ answer r t=second j := by
  obtain ⟨_,a,_,c⟩ := natural h k l
  obtain ⟨_,u,_,v⟩ := (response h g).2.2 k j l b
  dsimp only [answer,waitFor,key]
  rw [a,u,v,c]
  rcases show j=0 ∨ j=1 ∨ j=2 by omega with rfl|rfl|rfl <;> decide

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Arco
