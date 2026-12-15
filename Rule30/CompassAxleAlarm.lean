import Rule30.CompassAxleCommand

/-!
Both halting conventions use main reads alone. No contact
made during a survey may trigger either report. The external
observer has three unbounded positions and a persistent pair.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Axle

open Queue (data code)
open Pulse (Word)
open CTS (Program Config initial halted next)
open ForwardSlice (Device device)
open ForwardRhythm (Read Hit)

def event (k : Option Nat) (slot : Nat) (bit : Option Bool) :=
  match k with
  | none => bit=none
  | some j => slot=j ∧ bit=some true

def wish {p : Program} (k : Option Nat) (c : Config p) := event k c.phase.val c.tape.head?

def Seen (d : Nat) (k : Option Nat) (s : State) :=
  ∃ e, Read d s.pair s.clock e ∧ event k s.slot e.bit

inductive Reports (d : Nat) (D : Device) (k : Option Nat) : State → Prop
  | read {s} : Seen d k s → Reports d D k s
  | follow {s t} : Command d D s t → Reports d D k t → Reports d D k s

def alarm (size d : Nat) (x : Row) (k : Option Nat) :=
  Reports d (ForwardLocal.serial size d x) k (first d x)

variable {d O : Nat} {p : Program} {w : Word} {D : Device} {c : Config p}
  {k : Option Nat} {s : State} {e : Hit}

theorem seen (g : Read d s.pair s.clock e) :
    Seen d k s ↔ event k s.slot e.bit := by
  constructor
  · rintro ⟨_,h,i⟩
    rwa [g.unique h]
  exact fun i => ⟨_,g,i⟩

theorem Tracks.seen (a : Tracks O s c) (h : ¬halted c) :
    Seen (data p).length k s ↔ wish k c := by
  obtain ⟨e,r,u⟩ := a.read
  rw [Axle.seen r,u,a.1,wish]
  cases j : c.tape with
  | nil => exact False.elim (h j)
  | cons => rfl

theorem ended (g : Read d s.pair s.clock e) (h : e.bit=none) :
    Reports d D k s ↔ event k s.slot none := by
  constructor
  · intro f
    cases f with
    | read l => rwa [seen g,h] at l
    | follow l =>
      obtain ⟨_,_,i,j,_⟩ := l
      obtain rfl := g.unique i
      rw [h] at j
      contradiction
  intro l
  exact .read ((seen g).mpr (h.symm ▸ l))

theorem Tracks.final (a : Tracks O s c) (h : halted c) :
    Reports (data p).length (device p) k s ↔ wish k c := by
  obtain ⟨t,e,i,j,z⟩ := a.empty h
  have l : Reports (data p).length (device p) k t ↔ wish k c := by
    rw [ended j z,wish,h]
    cases k <;> simp [event]
  constructor
  · intro f
    cases f with
    | read m =>
      obtain ⟨_,r,u⟩ := a.read
      rw [Axle.seen r,u,h] at m
      cases k <;> simp [event] at m
    | follow m r =>
      obtain rfl := i.unique m
      exact l.mp r
  exact fun g => .follow i (l.mpr g)

theorem sound (a : Tracks O s c) (g : Reports (data p).length (device p) k s) :
    Halts next (wish k) c := by
  induction g generalizing c with
  | read m =>
    by_cases e : halted c
    · exact ⟨0,(a.final e).mp (.read m)⟩
    exact ⟨0,(a.seen e).mp m⟩
  | follow i j ih =>
    by_cases e : halted c
    · exact ⟨0,(a.final e).mp (.follow i j)⟩
    obtain ⟨n,l⟩ := ih (a.advance e i)
    exact ⟨n+1,l⟩

theorem complete (a : Tracks O s c) (g : Halts next (wish k) c) :
    Reports (data p).length (device p) k s := by
  obtain ⟨n,l⟩ := g
  induction n generalizing s c with
  | zero =>
    by_cases e : halted c
    · exact (a.final e).mpr l
    exact .read ((a.seen e).mpr l)
  | succ n ih =>
    rw [iterateSource] at l
    by_cases e : halted c
    · rw [show next c=c by rw [next,e]] at l
      exact ih a l
    obtain ⟨t,h,i⟩ := a.step e
    exact .follow h (ih i l)

theorem correct (p : Program) (w : Word) (k : Option Nat) :
    Halts next (wish k) (initial p w) ↔
      alarm p.size (data p).length ((code p).row w) k := by
  rw [alarm,ForwardLocal.table,ForwardTandem.loaded]
  exact ⟨complete (tracks p w),sound (tracks p w)⟩

theorem ordinary (p : Program) (w : Word) :
    Halts next halted (initial p w) ↔
      alarm p.size (data p).length ((code p).row w) none := by
  rw [←correct]
  simp [Halts,wish,event,halted]

theorem marked (p : Plan.Target) (w : Word) :
    Halts next p.marked (initial p.prog w) ↔
      alarm p.prog.size (data p.prog).length ((code p.prog).row w) (some p.mark.val) := by
  rw [←correct]
  simp [Halts,wish,event,Plan.Target.marked,Fin.ext_iff]

end Rule30.Rotor.Front.Pair.Compass.Axle
