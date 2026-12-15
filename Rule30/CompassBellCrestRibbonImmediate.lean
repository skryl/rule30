import Rule30.CompassBellCrestRibbonEarly

/-!
At a live command row the marked predicate agrees with the five
adjacent physical cells immediately. The absolute detector checks
the very same word on every intervening ordinary tick.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Ribbon
open Pulse (Word)
open Queue.Flare
open Queue.Flare.Relay (target program atStep oneMore)
open Relay (Before earlier stamp gap alarm literal listen force)

def now : Simulation (@CTS.next program) target.marked trigger where
  Rel s x := ∃ w j, Before w j ∧ s=atStep w j ∧ x=snapshot w j
  finish := by
    rintro _ _ ⟨w,j,h,rfl,rfl⟩ m
    exact ⟨0,(marked h).mpr m⟩
  advance := by
    rintro _ _ ⟨w,j,h,rfl,rfl⟩ m
    have d := (advance j).1
    refine ⟨clock (j+1)-clock j,by omega,⟨w,j+1,h.next m,?_,?_⟩,?_⟩
    · rw [atStep,atStep,oneMore]
    · rw [snapshot,snapshot,←run_add,Nat.add_sub_of_le (by omega)]
    intro t l
    rw [snapshot,←run_add]
    exact premature (h.next m) _ (by omega)

theorem startNow (w : Word) : now.Rel (CTS.initial program w) (code.row w) :=
  ⟨w,0,fun _ l => by omega,rfl,rfl⟩

theorem localNow (w : Word) :
    trigger.eventually (code.row w) ↔ Halts CTS.next target.marked (CTS.initial program w) :=
  (now.correct (startNow w)).symm

theorem immediate {s x} (h : now.Rel s x) : trigger.fires x ↔ target.marked s := by
  obtain ⟨w,j,e,rfl,rfl⟩ := h
  exact marked e

theorem currentNow {w j} (e : Before w j) : Live w (clock j) := by
  intro t l
  exact current e t (by unfold clock at l;unfold stamp;omega)

theorem identified {s r x} (a : now.Rel s x) (b : now.Rel r x) : s=r := by
  obtain ⟨w,t,h,rfl,u⟩ := a
  obtain ⟨v,j,g,rfl,p⟩ := b
  have y := u.symm.trans p
  rw [snapshot,snapshot,encoded,encoded] at y
  obtain ⟨rfl,q⟩ := uniqueRow (currentNow h) (currentNow g) y
  rcases Nat.lt_trichotomy t j with l|l|l
  · exact False.elim ((Nat.ne_of_lt (strict l)) q)
  · rw [l]
  exact False.elim ((Nat.ne_of_lt (strict l)) q.symm)

theorem delayed (w : Word) (t : Nat) :
    Early.First (code.row w) 9 t ↔ first (code.row w) (t+29) := by
  rw [show (9:Int)=site 0 by decide,Early.timing (port w).ready]
  rw [show t+11+flightTime 0=t+29 by unfold flightTime;omega]

theorem directCertificate :
    ∃ e : Encoding, ∃ d : Detector, ∃ s : Simulation (@CTS.next program) target.marked d,
      (∀ w, s.Rel (CTS.initial program w) (e.row w)) ∧
      (∀ {a b x}, s.Rel a x → s.Rel b x → a=b) ∧
      (∀ {a x}, s.Rel a x → (d.fires x ↔ target.marked a)) ∧
      (∀ w, d.eventually (e.row w) ↔ Halts CTS.next target.marked (CTS.initial program w)) :=
  ⟨code,trigger,now,startNow,fun a b => identified a b,fun a => immediate a,localNow⟩

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Ribbon
