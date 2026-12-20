import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatWestAdderLoopLoomFlow

/-!
Consumption of one or more complete instructions at any place in
a pulse stream. The unconsumed suffix drives the next register
directly, including across a turn of the repeating program.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Adder.Joint.Loop.Loom
open Carrier (ray)
open Commands (Op)
set_option maxRecDepth 6900
set_option maxHeartbeats 2700000

structure Held (x : Row) (t : Nat) (j : Int) (p : Stream) (h : Bool) : Prop where
  input : Sends x t j p
  data : read8 x t j=entry false h

variable {x : Row} {t : Nat} {j : Int} {p : Stream} {a : Instruction} {h : Bool} {s : Code}

theorem Held.read (g : Held x t j p h) : ray x t (j+8)=h :=
  (Cursor.raw (l:=[]) ⟨trivial,g.data⟩).2

theorem Held.shift (g : Held x t j (emit a p) h) :
    Sends x (t+9) (j+6) (cat (short a.data) p) ∧
    read8 x (t+9) (j+6)=entry (now a.data (a.input h)) false := by
  let d := polarity a.data a.invert
  have f : Sends x t (j+4)
      (cat (selectRail d) (D (cat (zero::short a.data) p))) :=
    g.input.across (congrArg Prod.fst g.data)
  obtain ⟨r,u⟩ := f.take
  have r0 : Feed x t (j+4) (selectRail d++[]) := by simpa using r
  have e := r0.tenRun
  have z : Cursor x t j [] (entry false h) := ⟨trivial,g.data⟩
  rw [z.view,show (selectRail d).length=8 by cases d <;> rfl] at e
  rw [show (selectRail d).length=8 by cases d <;> rfl] at u
  have y := routeTable d h (ray x t (j+9)) (ray x t (j+10))
    (ray x t (j+11)) (ray x t (j+12)) (ray x t (j+13)) (ray x t (j+14))
  rw [←e] at y
  have k : port x (t+8) (j+4+2)=zero := y.1
  have l : Sends x (t+8) (j+4+2) (cat (zero::short a.data) p) := u.move k
  rw [show t+9=t+8+1 by omega,show j+6=j+4+2 by omega]
  refine ⟨l.tail,?_⟩
  rw [step8,k,Instruction.input,←nextMode]
  exact y.2

theorem Held.step (g : Held x t j (emit a p) h) :
    ray x (t+9) (j+10)=now a.data (a.input h) ∧
    ray x (t+9) (j+14)=false ∧
    value x (t+9) (j+6) a.data.length=a.out h ∧
    Held x (t+a.cost) (j+6) p (a.flag h) := by
  obtain ⟨f,d⟩ := g.shift
  obtain ⟨r,u⟩ := f.take
  have z : Cursor x (t+9) (j+6) (short a.data++[]) (entry (now a.data (a.input h)) false) :=
    ⟨by simpa using r,d⟩
  have q := z.raw
  rw [show j+6+4=j+10 by omega,show j+6+8=j+14 by omega] at q
  obtain ⟨m,y⟩ := z.round (by simp [Instruction.data])
  rw [shortLength,Nat.add_assoc] at u
  rw [Nat.add_assoc] at y
  exact ⟨q.1,q.2,m,u,y.data⟩

theorem Held.program (g : Held x t j (block s p) h) :
    Trace x t j h s ∧
    Held x (t+ticks s) (j+6*↑s.length) p (final h s) := by
  induction s generalizing t j h with
  | nil =>
    rw [Trace]
    exact ⟨g.read,by simpa [ticks,block,final] using g⟩
  | cons a s ih =>
    rw [block] at g
    obtain ⟨b,e,f,u⟩ := g.step
    obtain ⟨c,d⟩ := ih u
    rw [Trace,ticks,List.length_cons,final,←Nat.add_assoc,
      show j+6*↑(s.length+1:Nat)=j+6+6*↑s.length by omega]
    exact ⟨⟨g.read,b,e,f,c⟩,d⟩

def state (s : Code) (h : Bool) : Nat → Bool
  | 0 => h
  | k+1 => final (state s h k) s

theorem Held.forever (z : s≠[]) (g : Held x t j (loop s) h) (k : Nat) :
    let u := t+ticks s*k
    let i := j+6*↑s.length*↑k
    Held x u i (loop s) (state s h k) ∧ Trace x u i (state s h k) s := by
  have f (k : Nat) :
      Held x (t+ticks s*k) (j+6*↑s.length*↑k) (loop s) (state s h k) := by
    induction k with
    | zero => simpa [state] using g
    | succ k ih =>
      rw [←fixed z] at ih
      have a := ih.program.2
      rw [state,Nat.mul_succ,←Nat.add_assoc,Int.natCast_add,Int.natCast_one,
        Int.mul_add (6*↑s.length),Int.mul_one,←Int.add_assoc]
      exact a
  have q := f k
  refine ⟨q,?_⟩
  rw [←fixed z] at q
  exact q.program.1

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Adder.Joint.Loop.Loom
