import Rule30.CouplerCompact
import Rule30.CompassQueueFlareMillMotion
/-! Unknown eastern distance. A fixed detector can even use
the entire half-line extending east from a finite western cutoff. -/
namespace Rule30.Copper.GuardFar
open Rotor.Front.Pair.Compass.Queue.Flare
open Coupler.Wicket (Ready Low FirstLow Gate fire before)
set_option maxRecDepth 8192
set_option Elab.async false
set_option maxHeartbeats 430000
open Coupler.Wicket (veto inhibited firstLow)
open Coupler.Wicket.Compact (Survives width transfer limit Same)
open Center.Reverse (word)
open Mill (slide slideRun slideWord)

variable {x y z E : Row} {q a d i j : Int} {t k : Nat}

def Tail (E x : Row) := ∃m, ∀i≥m, x i=E i

def Input (E : Row) (q : Int) (x : Row) (a : Int) :=
  Ready x a ∧ a≤q ∧ a%143=q%143 ∧ Tail E x

def View (x y : Row) (i : Int) (t : Nat) :=
  ∀u≤t,∀j≥i,run x u j=run y u j

abbrev Test := Row → Nat → Prop

def Observable (f : Test) :=
  ∀x t, f x t → ∃i, ∀y, View x y i t → f y t

theorem exterior (e : Input E q x a) (h : i<a) : x i=bit (2+(i-q)) := by
  rw [e.1.1.1 i h]
  exact same (by have := e.2.2.1;omega)

theorem copied (e : ∀j, i-↑t≤j → x j=y j) : View x y i t := by
  intro u l j p
  exact light_cone (fun m v _ => e m (by omega))

theorem sameEast (e : Tail E x) (g : ∀j≥i,x j=y j) : Tail E y := by
  obtain ⟨m,r⟩ := e
  exact ⟨max i m,fun j l => (g j (by omega)).symm.trans (r j (by omega))⟩

theorem shift (e : Ready x a) (d : Int) : Ready (slide x (a-d)) d := by
  have r (j : Int) : slide x (a-d) (d+j)=x (a+j) := by
    rw [slide,show d+j+(a-d)=a+j by omega]
  have p : fire (slide x (a-d)) d ↔ fire x a := by
    rw [fire,fire,slideWord,show d+(a-d)=a by omega,r,r,r]
  rw [Ready,Gate,slideWord,slideWord,show d+(a-d)=a by omega,p,r]
  refine ⟨⟨?_,e.1.2⟩,e.2⟩
  intro j l
  rw [slide,e.1.1 _ (by omega)]
  exact same (by omega)

theorem move (e : Survives x a k) (d : Int) :
    Survives (slide x (a-d)) d k := by
  refine ⟨shift e.1 d,?_⟩
  intro j p u
  rw [Low,slideRun,slide,show d+3+(a-d)=a+3 by omega] at u
  exact e.2 j p u

theorem place (q i : Int) : ∃a : Int,a≤q ∧ a%143=q%143 ∧ a≤i := by
  exact ⟨q-143*↑(q-i).toNat,by omega,by omega,by omega⟩

end Rule30.Copper.GuardFar
