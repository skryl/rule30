import Rule30.TrackVoltageEcho

namespace Rule30.TrackSignal.West
open Rotor.Front.Pair.Compass hiding after bit
open Queue.Fast (Clock raw shape)
open Queue.Binary (age body)
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Ruler (frame)
set_option maxRecDepth 8192
set_option Elab.async false
open Track (machine Approaches boundary Ends)
open Track.Timing (ten warning)
open Span (clock stride picture)

/-! A one-hop westward transmission. This test reads the two
sites strictly west of the source, before and after one tick.
The diagnostic changes the source alone. -/

def Contact (x : Row) (i : Int) := x (i-1)=false ∧ Rule30.step x (i-1)≠x (i-2)

theorem contact (x : Row) (i : Int) :
    Contact x i ↔ x (i-1)=false ∧ x i=true := by
  rw [Contact,Rule30.step,show i-1-1=i-2 by omega,show i-1+1=i by omega]
  cases x (i-2) <;> cases x (i-1) <;> cases x i <;> decide

def off (x : Row) (i : Int) : Row := fun k => if k=i then false else x k

theorem veto {x : Row} {i : Int} (h : Contact x i) :
    Rule30.step (off x i) (i-1)=x (i-2) ∧
      Rule30.step (off x i) (i-1)≠Rule30.step x (i-1) := by
  have v : Rule30.step (off x i) (i-1)=x (i-2) := by
    rw [Rule30.step,show i-1-1=i-2 by omega,show i-1+1=i by omega]
    simp [off,localRule,h.1,show i-2≠i by omega]
  exact ⟨v,by rw [v];exact Ne.symm h.2⟩

def PairHit (x : Row) (i : Int) := Contact x i ∨ Contact (Rule30.step x) (i+1)

theorem pair (x : Row) (i : Int) (e : x (i+1)=false) (f : x (i+2)=false) :
    (PairHit x i ↔ x i=true) ∧ ¬(Contact x i ∧ Contact (Rule30.step x) (i+1)) := by
  simp only [PairHit,contact,show i+1-1=i by omega,Rule30.step,
    show i+1+1=i+2 by omega,e,f]
  cases x (i-1) <;> cases x i <;> decide

end Rule30.TrackSignal.West
