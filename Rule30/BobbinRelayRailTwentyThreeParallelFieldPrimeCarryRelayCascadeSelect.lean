import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayCascadeCompare

/-!
At any programmed comparison, reversing the single incoming control
changes the next physical decision exactly when the two comparisons
disagree. If the program ends here the same criterion governs every
later positive report on the periodic supply.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

namespace Field.Pair.Prime.SixPulse.Command.Cascade
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)
open Trio.Logic (Prefix)

variable {x y s : Tape} {n i j k m l t : Nat} {a : Fin 5} {b d : Bool}

open Trio.Logic.Store
open Rule30.Complexity
open Positive (Pin)

variable {α : Type}

namespace Compare

theorem choose (h : Header α) (r : α → Bool) (u : Program α) (f g : Task α)
    (e : safe r (h.choice r) u)
    (m : permits r (if result r (h.choice r) u then g else f)) :
    let b := result r (h.choice r) u
    let p := finish h.point u
    let w := select f g
    let q := p.advance w
    let z := Rule30.run (h.board r (u++[w]) [])
    let c := equal r (if b then g else f)
    z (p.tick+9) (p.site-1)=b ∧ z (q.tick+9) (q.site-1)=c ∧
      ∀k : Nat,z (q.tick+4008*(k+1)+2499) (q.site-1842*↑(k+1:Nat)-1049)=c := by
  obtain ⟨a,d⟩ := endpoint r (result r (h.choice r) u) f g
  have l : safe r (h.choice r) (u++[select f g]) :=
    (safe_append _ _ _ _).mpr ⟨e,a.mpr m,True.intro⟩
  have t := h.endAt r _ [] l
  rw [finish_append,result_append,finish,finish,result,result,d] at t
  exact ⟨h.read r u [select f g] [] e,t.read,t.report (Point.after _ _)⟩

theorem forced (h : Header α) (r : α → Bool) (u : Program α) (f g : Task α)
    (d : Bool) (e : safe r (h.choice r) u)
    (m : permits r (if d then g else f)) :
    let p := finish h.point u
    let w := select f g
    let q := p.advance w
    let z := Rule30.run (h.board r (u++[w]) [])
    let y := changed z (p.tick+9) (p.site-1) d
    let c := equal r (if d then g else f)
    y (q.tick+9) (q.site-1)=c ∧
      ∀k : Nat,y (q.tick+4008*(k+1)+2499) (q.site-1842*↑(k+1:Nat)-1049)=c := by
  obtain ⟨a,v⟩ := endpoint r d f g
  have t := h.force r u [] [] (select f g) d e (a.mpr m)
  dsimp only [path,id] at t
  rw [v] at t
  exact ⟨t.read,t.report (Point.after _ _)⟩

theorem sensitivity (h : Header α) (r : α → Bool) (u : Program α) (f g : Task α)
    (e : safe r (h.choice r) u) (l : permits r f) (m : permits r g) (k : Nat) :
    let p := finish h.point u
    let w := select f g
    let q := p.advance w
    let z := Rule30.run (h.board r (u++[w]) [])
    let y := changed z (p.tick+9) (p.site-1) (!z (p.tick+9) (p.site-1))
    let t := q.tick+4008*(k+1)+2499
    let a := q.site-1842*↑(k+1:Nat)-1049
    (y (q.tick+9) (q.site-1)≠z (q.tick+9) (q.site-1) ↔ equal r f≠equal r g) ∧
    (y t a≠z t a ↔ equal r f≠equal r g) := by
  have a : ∀b : Bool,permits r (if b then g else f) := by
    intro b;cases b;exact l;exact m
  obtain ⟨s,i,j⟩ := choose h r u f g e (a _)
  obtain ⟨c,v⟩ := forced h r u f g (!(result r (h.choice r) u)) e (a _)
  dsimp only
  rw [s,c,v,i,j]
  cases result r (h.choice r) u <;> simp [ne_comm]

end Compare

end Field.Pair.Prime.SixPulse.Command.Cascade
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
