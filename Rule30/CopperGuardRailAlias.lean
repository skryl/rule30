import Rule30.CopperGuardRailWindow
import Rule30.CopperGuardForever
/-!
No fixed local predicate that recurs on a positive input can
stay absent on a negative input. Even an arbitrarily long finite
history on a bounded window is covered. The pair below uses the
same eight-rule table for a halt and an increment loop.
-/
namespace Rule30.Copper.GuardRail
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Ruler (frame)
open CTS (Program)
open DoubleRelay.Bobbin.Track.Retry
open Rail (lag block site record)
open GuardSuffix (Sensor Filter Entry Solves path Hit Meets)
set_option maxRecDepth 8192
set_option Elab.async false

open DoubleRelay.Bobbin.Track.Fixed (input source)
open GuardForever (away start never)

abbrev Tube := Nat → Row
def future (p : Program) (w : Word) (u : Nat) : Tube :=
  fun t => view p ((Queue.code p).row w) (u+t)

def Local (r : Nat) (f : Tube → Prop) :=
  ∀x y : Tube, (∀t i,-↑r≤i → i≤↑r → x t i=y t i) → (f x ↔ f y)

def Repeats (p : Program) (w : Word) (f : Tube → Prop) :=
  ∀n,∃t,n≤t ∧ f (future p w t)

variable {r : Nat} {f : Tube → Prop}

theorem transfer (p : Program) (w v : Word) (h : Local r f)
    (a : Repeats p w f) : Repeats p v f := by
  obtain ⟨s,t,e⟩ := common p w v r
  intro n
  obtain ⟨u,l,q⟩ := a (s+n)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show s≤u by omega)
  refine ⟨t+k,by omega,(h (future p w (s+k)) _ ?_).mp q⟩
  intro d i g b
  rw [future,future,Nat.add_assoc,Nat.add_assoc]
  exact e _ _ g b

def halt : Fin 1 → Two.Instr (Fin 1) := fun _ => .halt

theorem obstruction (h : Local r f) (x y : Nat) :
    ¬((Repeats source (input halt (start x)) f ↔
        Halts (Two.step halt) (Two.stopped halt) (start x)) ∧
      (Repeats source (input away (start y)) f ↔
        Halts (Two.step away) (Two.stopped away) (start y))) := by
  rintro ⟨l,m⟩
  exact never _ (m.mp (transfer _ _ _ h (l.mpr ⟨0,rfl⟩)))

theorem sameTail (x y : Nat) :
    ∃a b : Nat,∀t,record source ((Queue.code source).row (input halt (start x))) (a+t)=
      record source ((Queue.code source).row (input away (start y))) (b+t) := by
  obtain ⟨a,b,e⟩ := common source (input halt (start x)) (input away (start y)) 0
  refine ⟨a,b,fun t => ?_⟩
  simpa only [view,Int.add_zero] using e t 0 (by decide) (by decide)

end Rule30.Copper.GuardRail
