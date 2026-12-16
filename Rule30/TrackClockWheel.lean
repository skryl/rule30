import Rule30.TrackClockWindow
import Rule30.DoubleRelayBobbinTrackResidues

namespace Rule30.TrackClock

open DoubleRelay.Bobbin.Track
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass.Queue
open HiddenTile.Ivy.Fifo (Word line config cursor)
open ForwardLoom.Spur
set_option Elab.async false

variable {p : CTS.Program} {w P : Word} {k i j t n a b : Nat}

/-- Only one possible alignment per eight commands is needed. -/
def detects (f : Nat → Nat) := ∃i,hit f (8*i+2)

theorem atTwo (e : iterateSource CTS.next (boundary P w) j=Timing.warning P) :
    j%8=2 := by
  change config (Shape.table P) (Weave.input w) j=_ at e
  have h : line (Shape.table P) (Weave.input w) j≠[] := by
    rw [line,e];intro h;cases h
  have a := HiddenTile.Ivy.Fifo.phase h
  rw [e] at a
  exact congrArg Fin.val a.symm

theorem aligned (h : 0<P.length) (a : Approaches P w) :
    detects (stream P w) ↔ Weave.Stops (machine P).compile (false,w) := by
  constructor
  · rintro ⟨i,q⟩
    exact sound h ⟨_,q⟩
  intro d
  obtain ⟨j,e⟩ := (a d).warning h
  have b := Nat.mod_add_div j 8
  rw [atTwo e] at b
  refine ⟨j/8,?_⟩
  rw [show 8*(j/8)+2=j by omega]
  exact triggered e

theorem script (q : Script.Table n) (s : Script.State n) :
    reports (strobes Script.source (Script.input q s)) ↔
      Halts (Two.step q) (Two.stopped q) s :=
  (exact (Script.alphabet.program_pos Script.machine) (Script.approaches q s)).trans
    (Script.fixed q s)


/-- a stores the previous group's phase-2 test. b stores a pair
ending in the previous group's phase-4 test. z is temporary. -/
structure Bank where
  a : Bool
  b : Bool
  z : Bool
deriving Repr, DecidableEq

def clear : Bank := ⟨false,false,false⟩
def update (r : Bank) (j : Fin 8) (x : Bool) :=
  match j.val with
  | 2 => {r with z:=x}
  | 4 => ⟨r.z,r.b,r.a && x⟩
  | 6 => ⟨r.a,r.z,false⟩
  | _ => r

def turn (k : Nat) : Fin 8 := ⟨k%8,Nat.mod_lt _ (by decide)⟩
def mark (f : Nat → Nat) (k : Nat) := classify (timer f k)
def state (f : Nat → Nat) : Nat → Bank
  | 0 => clear
  | k+1 => update (state f k) (turn k) (mark f k)

def alarm (f : Nat → Nat) (k : Nat) :=
  decide (turn k=6) && (state f k).b && mark f k

theorem rotate (i : Nat) (j : Fin 8) : turn (8*i+j.val)=j := by
  apply Fin.ext
  rw [turn]
  dsimp only
  rw [Nat.mul_add_mod,Nat.mod_eq_of_lt j.isLt]

theorem stepAt (f : Nat → Nat) (i j : Nat) (h : j<8 := by decide) :
    state f (8*i+(j+1))=update (state f (8*i+j)) ⟨j,h⟩ (mark f (8*i+j)) := by
  rw [←Nat.add_assoc,state,show turn (8*i+j)=⟨j,h⟩ from rotate i ⟨j,h⟩]

theorem cycle (f : Nat → Nat) (i : Nat) :
    state f (8*(i+1)) =
      ⟨mark f (8*i+2),(state f (8*i)).a && mark f (8*i+4),false⟩ := by
  rw [Nat.mul_succ]
  rw [stepAt f i 7,stepAt f i 6,stepAt f i 5,stepAt f i 4,stepAt f i 3,stepAt f i 2,stepAt f i 1,stepAt f i 0]
  rfl

theorem kept (f : Nat → Nat) (i : Nat) :
    (state f (8*i+6)).b=(state f (8*i)).b := by
  rw [stepAt f i 5,stepAt f i 4,stepAt f i 3,stepAt f i 2,stepAt f i 1,stepAt f i 0]
  rfl

theorem output (f : Nat → Nat) (i : Nat) :
    alarm f (8*i+6)=true ↔ (state f (8*i)).b=true ∧ accepts (gap f (8*i+6)) := by
  have h : turn (8*i+6)=6 := rotate i 6
  rw [alarm,h,decide_eq_true rfl, Bool.true_and,kept,Bool.and_eq_true,mark,classified]


theorem pass (f : Nat → Nat) (i : Nat) :
    alarm f (8*(i+2)+6)=true ↔ hit f (8*i+2) := by
  rw [output,cycle f (i+1),cycle f i]
  dsimp only
  rw [Bool.and_eq_true,mark,mark,classified,classified,hit,
    show 8*(i+1)+4=8*i+2+10 by omega,show 8*(i+2)+6=8*i+2+20 by omega]
  exact and_assoc

theorem wheel (f : Nat → Nat) :
    (∃j,alarm f j=true) ↔ detects f := by
  constructor
  · rintro ⟨j,h⟩
    have e := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp
      ((Bool.and_eq_true _ _).mp h).1).1
    have r : j%8=6 := congrArg Fin.val e
    obtain ⟨i,rfl⟩ : ∃i,j=8*i+6 := ⟨j/8,by omega⟩
    match i with
    | 0 => rw [output] at h;cases h.1
    | 1 =>
      rw [output,cycle f 0] at h
      cases h.1
    | i+2 => exact ⟨i,(pass f i).mp h⟩
  rintro ⟨i,u⟩
  exact ⟨_,(pass f i).mpr u⟩


theorem wheelFixed (q : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n)) :
    (∃j,alarm (strobes Fixed.source (Fixed.input q s)) j=true) ↔
      Halts (Two.step q) (Two.stopped q) s :=
  (wheel _).trans ((aligned (List.length_pos_iff.mpr Fixed.nonempty)
    (Fixed.approaches q s)).trans (Fixed.correct q s))

theorem wheelTwin (q : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n)) :
    (∃j,alarm (strobes Twin.Fixed.program (Twin.Fixed.seed q s)) j=true) ↔
      Halts (Two.step q) (Two.stopped q) s :=
  (wheel _).trans ((aligned (List.length_pos_iff.mpr Twin.Fixed.nonempty)
    (Twin.approaches Universal.program (Universal.initial q s))).trans (Twin.Fixed.correct q s))

theorem wheelScript (q : Script.Table n) (s : Script.State n) :
    (∃j,alarm (strobes Script.source (Script.input q s)) j=true) ↔
      Halts (Two.step q) (Two.stopped q) s :=
  (wheel _).trans ((aligned (Script.alphabet.program_pos Script.machine)
    (Script.approaches q s)).trans (Script.fixed q s))


end Rule30.TrackClock
