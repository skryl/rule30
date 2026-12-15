import Rule30.CompassBellApertureSevenSoundCensusLayout

/-! The selected contact is the actual empty launch iff the
source exhausts. Every earlier legal tap is low and every
positive wait is the unique raw transition of the loaded clock. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Census
open Rotor.Front.Pair.Compass.Queue
open Flare
open Focus.Path (elapsed)
open SparseTag (Bits)

def source (v : Bits) (b : Bool) := Focus.Path.state program (raw v b)
def Live (v : Bits) (b : Bool) := Focus.Path.live program (raw v b)
def point (v : Bits) (b : Bool) (i : Nat) := ForwardLoom.Spark.tap (clock v b) i+↑(start v b i)

variable (v : Bits) (b : Bool) {i j : Nat}

theorem rawMoves (h : Live v b (i+1)) :
    let c := clock v b
    let s := source v b i
    let z := elapsed program (raw v b) i
    c.State s z ∧ c.parse (c.row z) (3*i) s.tape=true ∧
    ∃u,0<u ∧ (∀d,c.RawMove (Fast.shape program) (c.row z) d ↔ d=u) ∧
      z+u=elapsed program (raw v b) (i+1) ∧ c.State (CTS.next s) (z+u) :=
  Focus.Path.move (loaded v b) (w:=raw v b) (seed v b).1 h

theorem liveAt (l : i≤index v.length) : Live v b i :=
  fun j h => liveTo v b _ (by omega)

theorem increasing (h : Live v b j) (l : i<j) : start v b i<start v b j :=
  Nat.mul_lt_mul_of_pos_left (Focus.Path.earlier (loaded v b)
    (w:=raw v b) (seed v b).1 h l) (positive _)

theorem legal (h : Live v b i) : (clock v b).E+elapsed program (raw v b) i=
    Rotor.Front.Pair.Compass.Queue.launch (3*i) (source v b i).tape := by
  rw [(seed v b).1];exact (Focus.Path.reaches h).2

theorem parsed (h : Live v b i) (j : Nat) (a : Bits) :
    let c := clock v b
    c.parse (c.row (elapsed program (raw v b) i)) j a=true ↔ j=3*i ∧ a=(source v b i).tape :=
  (clock v b).parsed (legal v b h) ..

theorem history (l : i≤index v.length) :
    run (code.row (b::v)) (start v b i) (point v b i)=true ↔ CTS.halted (source v b i) := by
  have g := (localAt v b l).physical (legal v b (liveAt v b l))
  rw [(seed v b).2,speed] at g
  rw [encoded]
  exact (iff_of_eq (congrArg (·=true) g)).trans (ForwardLoom.Spark.vacant ..)

theorem prior (h : i<index v.length) :
    run (code.row (b::v)) (start v b i) (point v b i)=false :=
  Bool.eq_false_iff.mpr (fun g => liveTo v b _ h ((history v b (Nat.le_of_lt h)).mp g))

theorem occupied (h : ¬Power (number v b)) (i : Nat) : ¬CTS.halted (source v b i) :=
  (rejected v b h).1 i

theorem laterLive (h : ¬Power (number v b)) (i : Nat) : Live v b i :=
  fun j _ => occupied v b h j

theorem canonical (e : b=parity v) :
    (clock v b).E+wait v=Rotor.Front.Pair.Compass.Queue.launch (3*index v.length) [] := by
  rw [(seed v b).1,vacant,e];exact appointed v

theorem stopTime (h : Power (number v b)) : start v b (index v.length)=time v := by
  have g := legal v b (liveTo v b)
  have a : (source v b (index v.length)).tape=[] := (accepted v b h).1
  rw [a] at g
  have e := Nat.add_left_cancel (g.trans (canonical v b (evenCount v b h)).symm)
  rw [start,time,e]

theorem trueEmpty (h : Power (number v b)) :
    (clock v b).E+wait v=Rotor.Front.Pair.Compass.Queue.launch (3*index v.length) [] :=
  canonical v b (evenCount v b h)

theorem genuine (h : Power (number v b)) :
    let c := clock v b
    let x := code.row (b::v)
    let i := index v.length
    Live v b i ∧ CTS.halted (source v b i) ∧
      c.parse (c.row (wait v)) (3*i) []=true ∧ start v b i=time v ∧
      point v b i=pin v ∧ run x (time v) (pin v)=true := by
  refine ⟨liveTo v b,(accepted v b h).1,
    ((clock v b).parsed (trueEmpty v b h) ..).mpr ⟨rfl,rfl⟩,
    stopTime v b h,?_,(Census.read v b).trans ((Census.select v b).mpr (evenCount v b h))⟩
  rw [point,stopTime v b h];exact position v b

theorem off :
    SparseTag.Strike.Bad (level (parity v)) ((clock v (!parity v)).E+wait v) := by
  rw [(seed _ _).1,arrival]
  exact bad _ _

theorem genuineIff :
    (∃i,Live v b i ∧ start v b i=time v ∧ CTS.halted (source v b i)) ↔
      Power (number v b) := by
  constructor
  · rintro ⟨i,_,_,g⟩
    exact (decision v b).mp ⟨i,g⟩
  intro h
  exact ⟨_,liveTo v b,stopTime v b h,(accepted v b h).1⟩

end Rule30.Watched.Control.Seven.Edge.Sound.Census
