import Rule30.CompassBellCrestGlimpseRun
import Rule30.CompassBellCrestRibbonImmediate

/-!
The same two adjacent bits at sites 7 and 8 on all Ribbon
tapes give exact immediate marked-state agreement. Each group
of three commands takes 26, 26 and 234 ordinary ticks.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Glimpse
open Pulse (Word)
open Queue.Flare (site)
open Queue.Flare.Relay (target program atStep oneMore)
open Relay (Before FirstMark earlier alarmTime)
open Ribbon (code port Safe Live uniqueRow encoded)

def trigger := edge 9
def clock (j : Nat) := 286*(j/3)+26*(j%3)
def snapshot (w : Word) (j : Nat) := run (code.row w) (clock j)

theorem firstEdge (w : Word) (t : Nat) :
    Arrived (code.row w) 9 t ↔
      ∃ j, FirstMark w j ∧ t=clock j := by
  rw [show (9:Int)=site 0 by decide,transport (port w).ready,Ribbon.exact]
  constructor
  · rintro ⟨j,m,g⟩
    have q := Ribbon.markAt m.2
    exact ⟨j,m,by unfold alarmTime at g;unfold clock;omega⟩
  rintro ⟨j,m,rfl⟩
  have q := Ribbon.markAt m.2
  exact ⟨j,m,by unfold alarmTime clock;omega⟩

theorem advance (j : Nat) :
    clock j+26≤clock (j+1) ∧ clock (j+1)≤clock j+234 := by
  unfold clock;omega

theorem strict {j k : Nat} (l : j<k) : clock j<clock k := by
  unfold clock;omega

variable {w : Word} {j : Nat}

theorem uninterrupted (e : Safe w) : ¬trigger.eventually (code.row w) := by
  rw [trigger,show (9:Int)=site 0 by decide,Glimpse.alarm (port w).ready]
  rintro ⟨t,g⟩
  exact Ribbon.dark e ⟨t,(Relay.literal _).mpr g⟩

theorem premature (e : Before w j) (t : Nat) (l : t<clock j) :
    ¬trigger.fires (run (code.row w) t) := by
  rcases Ribbon.all w with ⟨h,_⟩|⟨i,m,_⟩
  · exact fun g => uninterrupted h ⟨_,g⟩
  have q := earlier e m
  have a := (firstEdge w _).mpr ⟨_,m,rfl⟩
  rcases Nat.lt_or_eq_of_le q with d|d
  · exact a.2 _ (Nat.lt_trans l (strict d))
  rw [d] at l
  exact a.2 _ l

theorem marked (e : Before w j) :
    trigger.fires (snapshot w j) ↔ target.marked (atStep w j) := by
  rcases Ribbon.all w with ⟨h,_⟩|⟨i,m,_⟩
  · exact iff_of_false (fun g => uninterrupted h ⟨_,g⟩) (h _)
  have q := earlier e m
  rcases Nat.lt_or_eq_of_le q with d|d
  · exact iff_of_false (premature (fun k u => (m.1 k u).2) _ (strict d)) (m.1 _ d).2
  rw [d]
  exact iff_of_true ((firstEdge w _).mpr ⟨_,m,rfl⟩).1 m.2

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
  rcases Ribbon.all w with ⟨_,f⟩|⟨i,m,f⟩
  · exact fun g => Ribbon.silent f ⟨t,g⟩
  have b := earlier e m
  exact (Ribbon.fired f).2 _ (by unfold clock at l;omega)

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

theorem directCertificate :
    ∃ e : Encoding, ∃ d : Detector, ∃ s : Simulation (@CTS.next program) target.marked d,
      (∀ w, s.Rel (CTS.initial program w) (e.row w)) ∧
      (∀ {a b x}, s.Rel a x → s.Rel b x → a=b) ∧
      (∀ {a x}, s.Rel a x → (d.fires x ↔ target.marked a)) ∧
      (∀ w, d.eventually (e.row w) ↔ Halts CTS.next target.marked (CTS.initial program w)) :=
  ⟨code,trigger,now,startNow,fun a b => identified a b,fun a => immediate a,localNow⟩

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Glimpse
