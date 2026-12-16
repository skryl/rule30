import Rule30.TrackLyricWatchGuard
import Rule30.PentaTollEastStrikeGridFifoAppend

/-! A finite table test for a bounded periodic one-bit path on every
Append input, even with an arbitrary additional eastern patch.
At the protected addresses, two successive western symbols suffice
to determine the full cone. Eight legal pairs cover every input. -/
namespace Rule30.TrackLyric.WatchAppend
open Penta.Toll.East
open StrikeGrid
open Fifo
open Penta.Toll.East.StrikeGrid.Fifo.Append (Command plan)
open Routing.Op (Pins)
open WatchGuard (Table site)
set_option Elab.async false
set_option maxHeartbeats 1250000
set_option maxRecDepth 900

def legal : Command → Command → Prop
  | some (some _), c => c≠none
  | _, c => c=none

def third : Command → Command
  | some (some _) => some (some false)
  | _ => none

def west (a b : Command) :=
  Append.load a (Append.load b (Append.load (third b) (fun _ => false)))

theorem pairs (p : List Bool) (k : Nat) : legal (plan p k) (plan p (k+1)) := by
  by_cases l : k+1<p.length
  · rw [plan,Stem.plan,Stem.plan,if_pos (by omega),if_pos l,List.getElem?_eq_getElem l]
    simp [legal]
  by_cases e : k<p.length
  · rw [plan,Stem.plan,Stem.plan,if_pos e,if_neg l,List.getElem?_eq_none (by omega)]
    rfl
  rw [plan,Stem.plan,Stem.plan,if_neg e,if_neg l]
  rfl

theorem lead {b c : Command} (h : legal b c) (x : Row) :
    Pins (Append.load c x) 69537 (Append.load (third b) (fun _ => false)) := by
  have r : Pins (Append.load none x) 69537 (Append.load none (fun _ => false)) :=
    supplyPins (direct:=false) (n:=0) Reference.card.slot (by intro j l u;omega)
  cases b with
  | none =>
    have e : c=none := h
    rw [e];exact r
  | some q =>
    cases q with
    | none =>
      have e : c=none := h
      rw [e];exact r
    | some a =>
      cases c with
      | none => exact False.elim (h rfl)
      | some z =>
        exact supplyPins (direct:=false) (n:=0) Append.card.slot (by intro j l u;omega)

theorem context (p : List Bool) (k : Nat) :
    Pins (Append.supply p k) 1118113 (west (plan p k) (plan p (k+1))) := by
  have v := lead (pairs p (k+1)) (fun _ => false)
  have m := Append.loadPins (plan p k) (Append.loadPins (plan p (k+1)) v)
  intro j a b
  have e := Append.controller.stock (plan p) k 3 j (by omega) b
  exact e.trans (m j a b)

theorem atPhase (p u : List Bool) (k d r : Nat) (e : d<524288) (l : r<69537) :
    run ((Append.install p).row u) (524288*k+d) (-524288-r)=
      run (west (plan p k) (plan p (k+1))) d (-524288-r) := by
  rw [run_add]
  apply light_cone
  intro j h a
  have w := (Append.runs (Append.seed p u) k).base j (by omega)
  exact w.trans (context p k j (by omega) (by omega))

def Certified (a : Table) :=
  ∀d : Fin 524288,a[d.val]<69537 ∧
    ∀b c : Command,legal b c → run (west b c) d.val (-524288-a[d.val])=false

variable {a : Table}

theorem idle (h : Certified a) (p u : List Bool) (t : Nat) (e : t%524288≠69556) :
    run ((Append.install p).row u) t (site a t)=false := by
  have l := Nat.mod_lt t (show 0<524288 by decide)
  obtain ⟨b,c⟩ := h ⟨_,l⟩
  have r := atPhase p u (t/524288) _ _ l b
  rw [Nat.div_add_mod] at r
  rw [site,if_neg e,r]
  exact c _ _ (pairs _ _)

theorem pulse (h : Certified a) (p u : List Bool) (t : Nat) :
    run ((Append.install p).row u) t (site a t)=true ↔
      ∃k,t=524288*k+69556 ∧ Append.queue p k=[] := by
  constructor
  · intro y
    by_cases e : t%524288=69556
    · rw [site,if_pos e] at y
      refine ⟨t/524288,by omega,(Append.empty _ _).mp ?_⟩
      rwa [←(Append.readings p u _).1,show 524288*(t/524288)+69556=t by omega]
    exact False.elim (Bool.false_ne_true ((idle h p u t e).symm.trans y))
  rintro ⟨k,rfl,q⟩
  rw [site,if_pos (by omega),(Append.readings _ _ _).1,Append.empty]
  exact q

end Rule30.TrackLyric.WatchAppend
