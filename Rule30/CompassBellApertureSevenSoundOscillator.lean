import Rule30.CompassBellApertureSevenSoundBeat
import Rule30.CompassBellApertureSevenSoundGuard

/-!
A literal 1110 on the same four sites ticks once every thirteen
updates. After the packet arrives, 0010 appears in place of 0011.
The rightmost site gives the first failure of its temporal period
on exactly that tick.
-/
namespace Rule30.Watched.Control.Seven.Edge.Sound
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry
open Canal (Lower)

def Ticks (x : Row) := face x=(true,true,true,false)
def Rings (s : Row) := ∀ t,face (run s t)=beat t
def Failed (s : Row) := ∃ t,run s (t+13) 0≠run s t 0

structure Break (s : Row) (t : Nat) : Prop where
  delay : 13≤t
  before : ∀ i<t,face (run s i)=beat i
  expected : beat t=(false,false,true,true)
  actual : face (run s t)=(false,false,true,false)

variable {s : Row} {t : Nat}

theorem tick (u : face (run s t)=beat t) : Ticks (run s t) ↔ t%13=0 := by
  have h : ∀ j : Fin 13,beat j.val=(true,true,true,false) ↔ j.val=0 := by decide +kernel
  have p := h ⟨t%13,by omega⟩
  simp only [beat,Canal.ground,Canal.field,Nat.mod_mod] at p
  rw [Ticks,u]
  exact p

theorem reading (u : face (run s t)=beat t) : run s t 0=Canal.clock t :=
  congrArg (fun x => x.2.2.2) u

theorem quiet (h : Lower s 0 0) (q : ¬alarm.eventually s) : Rings s := by
  intro t
  have z : Quiet s t := fun i _ g => q ⟨i,g⟩
  exact normal (z.lower h)

theorem Rings.cadence (z : Rings s) (t : Nat) : Ticks (run s t) ↔ t%13=0 := tick (z t)

theorem Rings.safe (z : Rings s) : ¬alarmBit.eventually s ∧ ¬Failed s := by
  constructor
  · rintro ⟨t,h⟩
    exact ordinary _ ((z t).symm.trans ((alarmBit_iff _).mp h))
  rintro ⟨t,h⟩
  apply h
  rw [reading (z _),reading (z _),Canal.clock,Canal.clock,show (t+13)%13=t%13 by omega]

theorem failure (h : Lower s 0 0) (a : First s t) (v : t%13=11) (l : 12≤t) :
    Break s (t+1) := by
  have p : Quiet s t := a.2
  refine ⟨by omega,?_,?_,disturbed (p.lower h) a.1 v⟩
  · intro i e
    have r : Quiet s i := fun j b => p j (by omega)
    exact normal (r.lower h)
  simp only [beat,Canal.ground,Canal.field,show (t+1)%13=12 by omega]
  rfl

theorem Break.cadence (h : Break s t) (i : Nat) (l : i<t) :
    Ticks (run s i) ↔ i%13=0 := tick (h.before i l)

theorem Break.first (h : Break s t) :
    alarmBit.fires (run s t) ∧ ∀ i<t,¬alarmBit.fires (run s i) := by
  refine ⟨(alarmBit_iff _).mpr h.actual,fun i l u => ?_⟩
  exact ordinary _ ((h.before i l).symm.trans ((alarmBit_iff _).mp u))

theorem Break.lost (h : Break s t) :
    run s t 0≠run s (t-13) 0 ∧ ∀ i,i+13<t → run s (i+13) 0=run s i 0 := by
  have a := h.delay
  constructor
  · have b := h.before (t-13) (by omega)
    rw [←period (t-13),Nat.sub_add_cancel a,h.expected] at b
    have e : run s (t-13) 0=true := congrArg (fun x => x.2.2.2) b
    have f : run s t 0=false := congrArg (fun x => x.2.2.2) h.actual
    rw [e,f]
    exact Bool.false_ne_true
  intro i l
  exact congrArg (fun x => x.2.2.2) ((h.before _ l).trans
    ((period _).trans (h.before i (by omega)).symm))

theorem Break.failed (h : Break s t) : Failed s :=
  ⟨t-13,by rw [Nat.sub_add_cancel h.delay];exact h.lost.1⟩

theorem outcome (n m : Nat) (b : Bool) :
    if b=true ∧ m≤n then Break (masked n m b) (arrival m+1) else Rings (masked n m b) := by
  split
  · rename_i r
    rw [r.1]
    exact failure (mounted _ _ _) (by rw [openGate r.2];exact first m)
      (by unfold arrival;omega) (by unfold arrival;omega)
  rename_i r
  exact quiet (mounted _ _ _) (mt (marked _ _ _).mp r)

theorem guarded (n m : Nat) (b : Bool) :
    (alarmBit.eventually (masked n m b) ↔ b=true ∧ m≤n) ∧
      (Failed (masked n m b) ↔ b=true ∧ m≤n) := by
  have h := outcome n m b
  split at h
  · rename_i r
    exact ⟨iff_of_true ⟨_,h.first.1⟩ r,iff_of_true h.failed r⟩
  rename_i r
  exact ⟨iff_of_false h.safe.1 r,iff_of_false h.safe.2 r⟩

end Rule30.Watched.Control.Seven.Edge.Sound
