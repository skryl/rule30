import Rule30.TrackCanvasDates
import Rule30.TrackCanvasFeedback

/-!
The two changing input cells can be followed independently through two
successive X to Y transfers. The alarm requires no state decoder and
can be applied directly to the ordinary row at any time.
-/
namespace Rule30.TrackCanvas
open DoubleRelay.Bobbin
open TagRelay.Apex
open TagRelay.Apex.Beacon
open Station
set_option Elab.async false
set_option maxHeartbeats 3000000

/-- The register rotates both live letters between two pairs of physical sites. -/
def letters (x : Row) (n : Nat) : Bool × Bool :=
  let r := run x (visit n+663)
  if n%2=0 then (r (-518),r (-458)) else (r (-458),r (-361))

theorem carry (p a b : Bool) (n : Nat) (l : n<4) :
    letters (install p a b) n=(a,b) := by
  have raw : ∀p a b : Bool, ∀n : Fin 4,
      let i := Bank.value (Long.state (tables p) (Bank.phase (initial a b)) n.val)
      (if n.val%2=0 then (Bank.a i,Bank.b i) else (Bank.b i,Bank.c i))=(a,b) := by
    decide +kernel
  obtain ⟨A,B,C,_⟩ := cells (enters (tables p) (initial a b)) n
  rw [letters,install,A,B,C]
  exact raw p a b ⟨n,l⟩

/-- The same two sites in each alphabet stay active for the entire infinite orbit. -/
theorem perpetual (n : Nat) : letters Feedback.live n=(true,true) := by
  by_cases l : n<4
  · exact carry true true true n l
  obtain ⟨A,B,C,_⟩ := cells (enters (tables true) (initial true true)) n
  rw [letters,Feedback.live,install,A,B,C]
  have U : ∃k,n=2*(k+1) ∨ n=2*(k+1)+1 := ⟨n/2-1,by omega⟩
  obtain ⟨k,h|h⟩ := U
  · rw [h,if_pos (by omega),rotateX,oneRound,loop]
    rfl
  rw [h,if_neg (by omega),rotateY,oneRound,loop]
  rfl

/-- One periodic-background installation per program. Only cells 1954 and 1955
carry the input. The displayed detector is a fixed simultaneous word. -/
theorem result (p : Bool) :
    ∃e : Encoding,∀a b : Bool,
      (∀c d : Bool,∀j : Int,e.row [a,b] j≠e.row [c,d] j ↔
        (j=1954 ∧ a≠c) ∨ (j=1955 ∧ b≠d)) ∧
      (∀n,sample p (e.row [a,b]) n=
        iterateSource CTS.next (startAt p a b) (Code.elapsed (startAt p a b) n)) ∧
      (∀n,n<4 → letters (e.row [a,b]) n=(a,b)) ∧
      (∀t,Stamp.detector.fires (run (e.row [a,b]) t) ↔
        ∃n,t=visit n ∧ (Code.epoch (startAt p a b) n).tape=[]) ∧
      (Stamp.detector.eventually (e.row [a,b]) ↔ Halts CTS.next CTS.halted (startAt p a b)) := by
  obtain ⟨e,h⟩ := encoding p
  refine ⟨e,?_⟩
  intro a b
  rw [h]
  refine ⟨?_,runs p a b,carry p a b,alarm p a b,detects p a b⟩
  intro c d j
  rw [h]
  exact difference p a b c d j

end Rule30.TrackCanvas
