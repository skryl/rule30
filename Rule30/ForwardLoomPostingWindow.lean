import Rule30.ForwardLoomPostingMove

/-! The common sample is inside the last spaced pass on every
input. The target can first appear only after this pass. -/
namespace Rule30.SparseTag.Posting
open Offset (raw central)
open Rotor.Front.Pair.Compass.Queue.Flare
open Focus.Path (state elapsed)

theorem span (d : Nat) (xs : Line) :
    ready d xs+(live xs).length=Select.index (d+1) xs+7 := by
  rw [live,List.length_append,show Select.U.length=7 from rfl,(times d xs).2.2.1];omega

variable (d m n : Nat) (b : Bool)

theorem sampleTime :
    let x := Offset.fields m n
    let w := raw (d+1) m n b
    let z := age d (central (m+n))
    elapsed program w (prior d x)<z ∧ z<elapsed program w (Select.base (d+1) x) := by
  let x := Offset.fields m n
  let y := central (m+n)
  have a : Select.size (d+1) x=Select.size (d+1) y := by
    rw [Offset.dimensions,Offset.representative]
  have g : Select.index (d+1) y=Select.base (d+1) x+14 := (Offset.alignment (d+1) m n).1
  have z := arrival d y
  have t := times d x
  have p := Select.path (d+1) x b
  have left := (Focus.Path.reaches (p:=program) (w:=Select.raw (d+1) x b)
    (k:=prior d x) (fun j h => p.live j (by unfold Select.index;omega))).2
  have right := (Focus.Path.reaches (p:=program) (w:=Select.raw (d+1) x b)
    (k:=Select.base (d+1) x) (fun j h => p.live j (by unfold Select.index;omega))).2
  rw [state,←At,(initial d x b).1] at left
  rw [state,←At,(Select.ready (d+1) x b).1] at right
  have len : (stream (Lift.space (Select.line x b))).length=14*(x.length+4) := by
    rw [lineSize,show Lift.space (Select.line x b)=Lift.raise 1 (Select.line x b) from rfl,
      Lift.width,Select.lineEq,List.length_append,List.length_cons,
      Books.tail,List.length_append,show Select.lead.length=2 from rfl]
    simp;omega
  constructor
  · apply Offset.order left z
    · rw [Select.length];omega
    change prior d x+(stream (Lift.space (Select.line x b))).length<_
    rw [span,len];omega
  apply Offset.order z right
  · rw [Select.length,span];omega
  change _<Select.base (d+1) x+(stream (Select.line x b)).length
  rw [span,(Offset.tapeSize ..).2];omega

theorem timely {i : Nat} (h : Mark (state program (raw (d+1) m n b) i)) :
    (station d m n).ticks<Record.stamp (raw (d+1) m n b) i := by
  have f := Select.before (d+1) (Offset.fields m n) b
  have l : Select.base (d+1) (Offset.fields m n)<i :=
    Nat.lt_of_not_ge fun z => (f i (by unfold Select.index;omega)).2 h
  have a : Focus.Path.live program (raw (d+1) m n b) i := by
    intro j g e
    rw [state,show i=j+(i-j) by omega,Focus.Path.plus] at h
    exact Rotor.Front.Pair.Compass.Queue.silent (p:=target) e _ h
  change (clock d m n b).P*age d (central (m+n))<_
  rw [(trace d m n b).time]
  apply Nat.mul_lt_mul_of_pos_left _ (clock d m n b).positive
  exact Nat.lt_trans (sampleTime d m n b).2 (Focus.Path.earlier (loaded d m n b) rfl a l)

end Rule30.SparseTag.Posting
