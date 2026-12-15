import Rule30.CompassQueueFlareThreeRun

/-! The first marked state can follow arbitrarily many actual
appends. The same arbitrary suffix can also give permanent
silence. The unrestricted converse has a five-bit counterexample. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Triplet
open Pulse (Word)
open CTS (initial next)
open ForwardLoom.Switch.Three (program target)
open Prefix (alarm)

def zeros : Nat → Word
  | 0 => [true,false]
  | n+1 => true::false::false::zeros n

variable (n : Nat)

theorem length : (zeros n).length=3*n+2 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [zeros,ih];omega

theorem writes (j : Nat) (l : j%3=0) :
    packets j (zeros n)=List.replicate (n+1) false ∧
      ¬Seen 1 j (zeros n) ∧ ¬Seen 2 j (zeros n) := by
  induction n generalizing j with
  | zero => simp [zeros,packets,picked,Seen,l]
  | succ n ih =>
    obtain ⟨a,b,c⟩ := ih (j+3) (by omega)
    rw [zeros,packets,packets,packets,a,List.replicate_succ]
    simp [Seen,picked,l,b,c,List.replicate_succ]

theorem supports : Supported (zeros n) := by
  refine ⟨?_,(writes n 3 rfl).2.1⟩
  rw [length]
  omega

theorem full :
    iterateSource next (initial program (false::true::false::zeros n)) (3*n+5)=
      row 2 (true::List.replicate (n+1) false) := by
  rw [show 3*n+5=(zeros n).length+3 by rw [length],
    atEnd _ _ (supports n).1,(writes n 3 rfl).1]

theorem truth (a b c : Bool) :
    alarm.eventually (machine.row (a::b::c::zeros n)) ↔ c=true ∨ (a=false ∧ b=true) := by
  rw [machine,detector]
  simp [Hit,(supports n).1,(writes n 3 rfl).2.2]

theorem missing :
    Halts next target.marked (initial program [false,false,false,false,true]) ∧
      ∀ k,¬alarm.eventually ((code k).row [false,false,false,false,true]) := by
  constructor
  · exact ⟨5,⟨rfl,rfl⟩⟩
  intro k
  rw [detector]
  simp [Hit,Seen]

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Triplet
