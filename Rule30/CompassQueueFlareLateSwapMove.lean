import Rule30.CompassQueueFlareLateSwapClock

/-! A single intervention replaces a parsed one by a parsed zero.
Both commands run for exactly their own durations and reach
uniquely parsed empty tapes. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Late.Swap
open Pulse (Word)
open ForwardLoom.Switch (Tape)
open Fast (Clock Top precision)
open Watched.Control.Motion.Vault (Ray.walk)
open Ruler (frame)
open CTS (initial next)

variable (v : Tape)

def changedRow : Row := fun i => edit v (i+98)

theorem aligned : (q v).tap 4+98=coord v 169 := by
  rw [q,(taps ..).2]
  unfold coord
  omega

theorem damagedRow : changedRow v=damaged (q v) 49 3 := by
  have a := editedFrame (q v) 49 3
  rw [show (q v).P*49=98 from rfl,
    show (q v).tap (3+1)+↑(98:Nat)=coord v 169 from aligned v] at a
  exact a

theorem full :
    ∀ i≥(q v).tap 9,changedRow v i=(q v).row 33 i := by
  intro i l
  rw [cutoff v] at l
  obtain ⟨k,rfl⟩ : ∃ k : Nat,i=coord v 57+↑k :=
    ⟨(i-coord v 57).toNat,by omega⟩
  have a : Top ((q v).row 49) (coord v 57) (Ray.walk 0xf50e1f 98) := (band v).run 98
  have b : Top ((q v).row 33) (coord v 57) (Ray.walk 0xf50e1f 66) := (band v).run 66
  rw [damagedRow,damaged,Copy.flip,a k,b k,show (q v).tap (3+1)=coord v 71 from (taps ..).2,
    show Ray.walk 0xf50e1f 98=Ray.walk 0xf50e1f 66 ^^^ 2^14 by decide +kernel,
    Nat.testBit_xor,Nat.testBit_two_pow]
  split
  · rw [decide_eq_true (by unfold coord at *;omega),Bool.xor_true,Bool.not_not]
  rw [decide_eq_false (by unfold coord at *;omega),Bool.xor_false]

theorem firstMove :
    (∀ t,(q v).RawMove [1,0] ((q v).row 0) t ↔ t=49) ∧
    ¬(q v).Mark 2 1 ((q v).row 0) ∧
    (q v).State (next (initial program [true])) 49 ∧
    (q v).parse ((q v).row 49) 3 [true]=true ∧
    (q v).Mark 2 1 ((q v).row 49) := by
  have a : (q v).E+0=launch 0 [true] := rfl
  have e : (q v).E+49=launch 3 [true] := rfl
  have p := ((q v).parsed e ..).mpr ⟨rfl,rfl⟩
  refine ⟨fun t => (q v).rawMove (p:=program) (loaded ..) a t,?_,
    ⟨3,rfl,e⟩,p,⟨3,[],rfl,p⟩⟩
  rintro ⟨j,u,g,h⟩
  rw [(((q v).parsed a ..).mp h).1] at g
  exact (by decide : ¬0/3%2=1) g

theorem replacement :
    (q v).parse (changedRow v) 3 [false]=true := by
  have e : (q v).E+33=launch 3 [false] := rfl
  exact transfer (show precision 3 [false]≤9 by decide)
    (fun i h => full v i (Int.le_of_lt h)) (((q v).parsed e ..).mpr ⟨rfl,rfl⟩)

theorem only (j : Nat) (w : Word) :
    (q v).parse (changedRow v) j w=true ↔ j=3 ∧ w=[false] := by
  refine ⟨fun h => unique h (replacement v),?_⟩
  rintro ⟨rfl,rfl⟩
  exact replacement v

theorem changedMove :
    ¬(q v).Mark 2 1 (changedRow v) ∧
    (∀ t,(q v).RawMove [1,0] (changedRow v) t ↔ t=24) := by
  refine ⟨?_,rawZero (replacement v) _⟩
  rintro ⟨j,w,_,h⟩
  exact (by decide : true≠false) (List.cons.inj ((only v j _).mp h).2).1

def originalEnd := (q v).row 57
def changedEnd : Row := fun i => run (edit v) 48 (i+146)

theorem completion :
    (∀ t,(q v).RawMove [1,0] ((q v).row 49) t ↔ t=8) ∧
    (q v).parse (originalEnd v) 6 []=true ∧
    (q v).parse (changedEnd v) 6 []=true ∧
    (∀ t,¬(q v).RawMove [1,0] (originalEnd v) t) ∧
    (∀ t,¬(q v).RawMove [1,0] (changedEnd v) t) := by
  have e : (q v).E+49=launch 3 [true] := rfl
  have f : (q v).E+57=launch 6 [] := rfl
  have z := ((q v).parsed f ..).mpr ⟨rfl,rfl⟩
  have g : changedEnd v=frame (changedRow v) ((q v).P*24) := by
    have shift (n : Nat) (i : Int) :
        run (changedRow v) n i=run (edit v) n (i+98) := by
      induction n generalizing i with
      | zero => rfl
      | succ n ih =>
        rw [run,run,Rule30.step,Rule30.step,ih,ih,ih,
          show i-1+98=i+98-1 by omega,show i+1+98=i+98+1 by omega]
    funext i
    rw [changedEnd,frame,show (q v).P*24=48 from rfl,shift,
      show i+↑(48:Nat)+98=i+146 by omega]
  have a : (q v).parse (changedEnd v) 6 []=true := by
    rw [g]
    exact transfer (show precision 6 []≤9 by decide)
      (propagated (c:=q v) (n:=33) (k:=9) (fun i h => full v i (Int.le_of_lt h)) 24) z
  exact ⟨fun t => (q v).rawMove (p:=program) (loaded ..) e t,z,a,
    emptyStops z _,emptyStops a _⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Late.Swap
