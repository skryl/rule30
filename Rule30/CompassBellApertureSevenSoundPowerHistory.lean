import Rule30.CompassBellApertureSevenSoundPowerTaps

/-! The selected contact is the actual empty launch iff the
source exhausts. Every earlier legal tap is low and every
positive wait is the unique raw transition of the loaded clock. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Population
open Rotor.Front.Pair.Compass.Queue
open Flare
open Focus.Path (elapsed)
open SparseTag (Bits)

def source (w : Bits) := Focus.Path.state program (raw w)
def Live (w : Bits) := Focus.Path.live program (raw w)
def point (w : Bits) (i : Nat) := ForwardLoom.Spark.tap (clock w) i+↑(start w i)

variable (w : Bits) {i j : Nat}

theorem rawMoves (h : Live w (i+1)) :
    let c := clock w
    let s := source w i
    let z := elapsed program (raw w) i
    c.State s z ∧ c.parse (c.row z) (3*i) s.tape=true ∧
    ∃u,0<u ∧ (∀d,c.RawMove (Fast.shape program) (c.row z) d ↔ d=u) ∧
      z+u=elapsed program (raw w) (i+1) ∧ c.State (CTS.next s) (z+u) :=
  Focus.Path.move (loaded w) (w:=raw w) (seed w).1 h

theorem liveAt (l : i≤trial w) : Live w i :=
  fun j h => liveTo w _ (by omega)

theorem increasing (h : Live w j) (l : i<j) : start w i<start w j :=
  Nat.mul_lt_mul_of_pos_left (Focus.Path.earlier (loaded w)
    (w:=raw w) (seed w).1 h l) (positive _)

theorem legal (h : Live w i) : (clock w).E+elapsed program (raw w) i=
    Rotor.Front.Pair.Compass.Queue.launch (3*i) (source w i).tape := by
  rw [(seed w).1];exact (Focus.Path.reaches h).2

theorem parsed (h : Live w i) (j : Nat) (v : Bits) :
    let c := clock w
    c.parse (c.row (elapsed program (raw w) i)) j v=true ↔ j=3*i ∧ v=(source w i).tape :=
  (clock w).parsed (legal w h) ..

theorem history (l : i≤trial w) :
    run (code.row w) (start w i) (point w i)=true ↔ CTS.halted (source w i) := by
  have g := (localAt w l).physical (legal w (liveAt w l))
  rw [(seed w).2,speed] at g
  rw [encoded]
  exact (iff_of_eq (congrArg (·=true) g)).trans (ForwardLoom.Spark.vacant ..)

theorem prior (h : i<trial w) :
    run (code.row w) (start w i) (point w i)=false :=
  Bool.eq_false_iff.mpr (fun g => liveTo w _ h ((history w (Nat.le_of_lt h)).mp g))

theorem occupied (h : ¬Power (number w)) (i : Nat) : ¬CTS.halted (source w i) :=
  (rejected w h).1 i

theorem laterLive (h : ¬Power (number w)) (i : Nat) : Live w i :=
  fun j _ => occupied w h j

theorem trueEmpty (h : Power (number w)) :
    (clock w).E+age w=Rotor.Front.Pair.Compass.Queue.launch (3*trial w) [] := by
  rw [(seed w).1,vacant];exact appointed h

theorem genuine (h : Power (number w)) :
    let c := clock w
    let x := code.row w
    let i := trial w
    Live w i ∧ CTS.halted (source w i) ∧
      c.parse (c.row (age w)) (3*i) []=true ∧ start w i=time w ∧
      point w i=pin w ∧ run x (time w) (pin w)=true := by
  refine ⟨liveTo w,(terminal h).1,((clock w).parsed (trueEmpty w h) ..).mpr ⟨rfl,rfl⟩,
    stopTime h,?_,(read w).trans ((calibrated w).mpr h)⟩
  rw [point,stopTime h];exact position w

theorem off (h : ¬Power (number w)) :
    SparseTag.Strike.Bad (order w.length (number w)) ((clock w).E+age w) := by
  have e : number w<top (bracket w) :=
    Nat.lt_of_le_of_ne (brackets w).2 (fun y => h ((choose w).mpr y))
  rw [(seed w).1,arrival]
  exact bad _ _ _ e

theorem notScheduled (h : ¬Power (number w)) (i : Nat) : start w i≠time w := by
  intro u
  have l := laterLive w h i
  have e : elapsed program (raw w) i=age w := Nat.eq_of_mul_eq_mul_left (positive _) u
  have r := (parsed w l (3*i) (source w i).tape).mpr ⟨rfl,rfl⟩
  rw [e] at r
  cases g : (source w i).tape with
  | nil => exact occupied w h _ g
  | cons b x =>
    rw [g] at r
    exact Bool.false_ne_true (((off w h).excludes (c:=clock w) _ b x).symm.trans r)

end Rule30.Watched.Control.Seven.Edge.Sound.Population
