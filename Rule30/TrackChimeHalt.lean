import Rule30.TrackChimeWire

namespace Rule30.TrackChime
open DoubleRelay.Bobbin.Track
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass.Queue
open HiddenTile.Ivy.Fifo (Word line config cursor)
open ForwardLoom.Spur
open ForwardLoom.Trio (raw tape)
open TrackClock
set_option Elab.async false

variable {P w : Word} {i j k l h d e : Nat}

/-- Only used to alternatively align all legitimate terminal quartets
to the same four timer residues. It is not needed by the gap detector. -/
def adjust (w : Word) := 11*first w%35

theorem position (hP : 0<P.length) (w : Word) (i : Nat) :
    arrival P w (adjust w) i%35=11*tone P w i%35 := by
  rw [arrival,physical,Nat.add_mod,TrackChime.scaled _ hP,adjust,tone]
  omega

theorem absolute (hP : 0<P.length)
    (a : Order.tune (tone P w i) (tone P w j) (tone P w k) (tone P w l)) :
    lock (arrival P w (adjust w) i) (arrival P w (adjust w) j)
      (arrival P w (adjust w) k) (arrival P w (adjust w) l) := by
  simp only [lock,position hP]
  unfold Order.tune at a
  omega

theorem necessary (hP : 0<P.length) (u : alarm (pulses P w d)) :
    Weave.Stops (machine P).compile (false,w) := by
  obtain ⟨a,b,c,z,g,v⟩ := u
  obtain ⟨i,_,rfl⟩ := g.1.1
  obtain ⟨j,_,rfl⟩ := g.2.1.1
  obtain ⟨k,_,rfl⟩ := g.2.2.1
  obtain ⟨l,_,rfl⟩ := g.2.2.2.2.1
  exact Order.sound hP ((mapped ..).mp g) ((check hP ..).mp v)

theorem exact (hP : 0<P.length) (a : Approaches P w) (d : Nat) :
    alarm (pulses P w d) ↔ Weave.Stops (machine P).compile (false,w) := by
  refine ⟨necessary hP,fun u => ?_⟩
  obtain ⟨i,j,f,m,_⟩ := Order.complete hP (a u)
  exact ⟨_,_,_,_,(mapped _ _ d i j _ _).mpr f,(check hP ..).mpr (Order.patternOf f m)⟩

theorem phased (hP : 0<P.length) (a : Approaches P w) :
    locked (pulses P w (adjust w)) ↔ Weave.Stops (machine P).compile (false,w) := by
  refine ⟨fun b => necessary hP (hears _ b),fun u => ?_⟩
  obtain ⟨i,j,f,m,_⟩ := Order.complete hP (a u)
  exact ⟨_,_,_,_,(mapped _ _ _ i j _ _).mpr f,absolute hP m⟩

variable {n : Nat} (q : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n))

/-- Pulse dates selected by the moving reader, with an arbitrary constant delay. -/
def events (p : CTS.Program) (v : Word) (d t : Nat) :=
  let x := (code p).row v
  ∃i,run x (Walker.time p v.length x i) (Walker.site p v.length x i)=true ∧
    d+Walker.time p v.length x i=t

def wire (q : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n)) :=
  events Fixed.source (Fixed.input q s)

theorem binary (d : Nat) :
    alarm (events (Binary.source q) (Binary.input q s) d) ↔
       Halts (Two.step q) (Two.stopped q) s :=
  (exact ((Weave.Counter.Small.symbols n).program_pos _) (Binary.approaches q s) d).trans
    (Binary.correct q s)

theorem twin (d : Nat) :
    alarm (events (Twin.source q) (Twin.input q s) d) ↔
       Halts (Two.step q) (Two.stopped q) s :=
  (exact ((Twin.symbols n).program_pos _) (Twin.approaches q s) d).trans (Twin.correct q s)

theorem fixedTwin (d : Nat) :
    alarm (events Twin.Fixed.program (Twin.Fixed.seed q s) d) ↔
       Halts (Two.step q) (Two.stopped q) s :=
  (twin Universal.program (Universal.initial q s) d).trans (Universal.fixed q s)

theorem fixed (d : Nat) :
    alarm (wire q s d) ↔ Halts (Two.step q) (Two.stopped q) s :=
  (exact (List.length_pos_iff.mpr Fixed.nonempty) (Fixed.approaches q s) d).trans
    (Fixed.correct q s)

def delay (v : Word) := 11*(body v + 1)%35

theorem boundedDelay (v : Word) : delay v<35 := Nat.mod_lt _ (by decide)

theorem delayEq (w : Word) : delay (init w)=adjust w := by
  rw [adjust,first,formula,Nat.pow_zero,Nat.one_mul,delay]

theorem withDelay (hP : 0<P.length) (a : Approaches P w) :
    locked (events (table P) (init w) (delay (init w))) ↔
      Weave.Stops (machine P).compile (false,w) := by
  rw [delayEq];exact phased hP a

theorem fixedPhase :
    locked (wire q s (delay (Fixed.input q s))) ↔ Halts (Two.step q) (Two.stopped q) s :=
  (withDelay (List.length_pos_iff.mpr Fixed.nonempty) (Fixed.approaches q s)).trans
    (Fixed.correct q s)

end Rule30.TrackChime
