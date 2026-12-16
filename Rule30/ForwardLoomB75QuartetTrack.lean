import Rule30.ForwardLoomB75QuartetAlarm

namespace Rule30.ForwardLoom.B75.Quartet
open Rule30.HiddenTile
open Rule30.HiddenTile.Holly
open Rule30.HiddenTile.Holly.Home.Nine
open Rule30.Recurrent (frame)
open Rule30.HiddenTile.Fir (view)
open Rule30.Routing.Op (LeftEq)
set_option Elab.async false

open Strike (alarm)
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin.Track
open DoubleRelay.Bobbin
open TrackChime (locked arrival pulses events lock delay)

def wait (v : Word) := 524288*(32*delay v%35)

theorem bounded (v : Word) : wait v<18350080 := by
  unfold wait
  have := Nat.mod_lt (32*delay v) (by decide : 0<35)
  omega

theorem equalPhase (v : Word) : wait v%35=delay v%35 := by unfold wait;omega

theorem align {p : CTS.Program} (h : Meter.wide p) (v : Word) :
    Grid (events p v (wait v)) := by
  intro t
  rintro ⟨j,_,rfl⟩
  exact Nat.dvd_add (Nat.dvd_mul_right _ _) ((Meter.aligned h _ _).aligned j)

theorem shift {P w : Word} {d e : Nat} (s : d%35=e%35)
    (a : locked (pulses P w d)) : locked (pulses P w e) := by
  obtain ⟨r,t,u,v,p,h⟩ := a
  obtain ⟨i,_,rfl⟩ := p.1.1
  obtain ⟨j,_,rfl⟩ := p.2.1.1
  obtain ⟨k,_,rfl⟩ := p.2.2.1
  obtain ⟨l,_,rfl⟩ := p.2.2.2.2.1
  refine ⟨_,_,_,_,(TrackChime.mapped _ _ e i j k l).mpr ((TrackChime.mapped ..).mp p),?_⟩
  have z (m : Nat) : arrival P w e m%35=arrival P w d m%35 := by
    rw [TrackChime.arrival,TrackChime.arrival,Nat.add_mod,Nat.add_mod d,s]
  rw [lock,z,z,z,z]
  exact h

theorem equivalence (P w : Word) :
    let p := Shape.table P
    let v := TrackChime.init w
    locked (events p v (wait v)) ↔ locked (events p v (delay v)) :=
  ⟨shift (P:=P) (w:=w) (equalPhase _),shift (P:=P) (w:=w) (equalPhase _).symm⟩

theorem hears {x : Row} (g : Base x 0 0) {P w : Word} (hp : 0<P.length)
    (a : Approaches P w) :
    (∃t,alarm.fires (drive x (events (Shape.table P) (TrackChime.init w)
      (wait (TrackChime.init w))) t)) ↔ Weave.Stops (machine P).compile (false,w) :=
  (triggered (align (Meter.shapeWide P) _) g).trans
    ((equivalence P w).trans (TrackChime.withDelay hp a))

variable {n : Nat} (q : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n))

def wire := TrackChime.wire q s (wait (Fixed.input q s))

theorem fixedGrid : Grid (wire q s) := align (p:=Fixed.source) (Meter.shapeWide _) _

theorem fixedResult {x : Row} (g : Base x 0 0) :
    (∃t,alarm.fires (drive x (wire q s) t)) ↔ Halts (Two.step q) (Two.stopped q) s :=
  (hears g (List.length_pos_iff.mpr Fixed.nonempty) (Fixed.approaches q s)).trans
    (Fixed.correct q s)

theorem binary {x : Row} (g : Base x 0 0) :
    (∃t,alarm.fires (drive x (events (Binary.source q) (Binary.input q s)
      (wait (Binary.input q s))) t)) ↔ Halts (Two.step q) (Two.stopped q) s :=
  (hears g ((Weave.Counter.Small.symbols n).program_pos _) (Binary.approaches q s)).trans
    (Binary.correct q s)

theorem twin {x : Row} (g : Base x 0 0) :
    (∃t,alarm.fires (drive x (events (Twin.source q) (Twin.input q s)
      (wait (Twin.input q s))) t)) ↔ Halts (Two.step q) (Two.stopped q) s :=
  (hears g ((Twin.symbols n).program_pos _) (Twin.approaches q s)).trans (Twin.correct q s)

theorem fixedReceiver : ∃e : Encoding,∀{k : Nat}
    (p : Fin k → Two.Instr (Fin k)) (r : Two.Config (Fin k)),
    (∃t,alarm.fires (drive (e.row []) (wire p r) t)) ↔ Halts (Two.step p) (Two.stopped p) r := by
  obtain ⟨e,g⟩ := stationary
  exact ⟨e,fun p r => fixedResult p r g⟩

end Rule30.ForwardLoom.B75.Quartet
