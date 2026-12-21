import Rule30.BobbinLogicTailPrimeEpochReleaseGate

/-!
Turn the chronological marker history into a statement on raw
configurations. The two preliminary ticks are absorbed into the
physical initial row by loading the exact inverse at the seed cut.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
namespace Field.Pair.Prime.Epoch.Half.Memory.Indexed
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open SixPulse Command Release
open Rule30.Pulse.Five (Formula)

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 10000000

variable {x s : Tape} {n i : Nat} {b : Bool}

private theorem rotate (j : Nat) :
    (cycle48.take 41).reverse ++ Twin.train cycle48.reverse [] j =
    Twin.train body [] j ++ (cycle48.take 41).reverse := by
  induction j with
  | zero => simp only [Twin.train,List.append_nil,List.nil_append]
  | succ j ih =>
    rw [Twin.train,Twin.train,←List.append_assoc,
      show (cycle48.take 41).reverse ++ cycle48.reverse =
        body ++ (cycle48.take 41).reverse by rfl,
      List.append_assoc,List.append_assoc,ih]

theorem clockAt (i : Nat) :
    (prefixAt i).reverse=Twin.train body [] (i+8) ++ (prep ++ Switch.two) := by
  rw [prefixAt,Crystal.film,List.reverse_append,List.reverse_reverse,rotate]
  rfl

theorem feed (i : Nat) (s : Tape) :
    fillTrace (prefixAt i).reverse (Repeat.unscan Switch.two s)=contact i s := by
  rw [clockAt,fill_append,fill_append,Repeat.packed]
  rfl

theorem enter (h : watch x n i b) (d : drop x n=Repeat.unscan Switch.two s) :
    Future (steps x (Release.date i)) n (gap b) ∧
    drop (steps x (Release.date i)) n=contact i s := by
  rw [watch,←List.reverse_reverse (prefixAt i)] at h
  obtain ⟨p,g⟩ := Live.split h
  rw [List.length_reverse,Release.length] at g
  rw [At,List.length_reverse,Release.length] at p
  refine ⟨g,?_⟩
  rw [Repeat.before,p,d,feed]

theorem receive (h : watch x n i b) (d : drop x n=Repeat.unscan Switch.two s) :
    drop (steps x (Release.date i+8)) n=result i b s := by
  obtain ⟨p,g⟩ := enter h d
  rw [Future,show (gap b).length=8 by cases b <;> rfl] at p
  rw [steps_add,Repeat.before,p,g]
  rfl

theorem shifted (h : watch x n i b) (d : drop x n=Repeat.unscan Switch.two s) :
    drop (steps x 2) n=s := by
  rw [watch,←List.reverse_reverse (prefixAt i),clockAt,List.reverse_append,
    List.reverse_append,List.append_assoc,List.append_assoc] at h
  obtain ⟨p,_⟩ := Live.split h
  have q : trace (steps x 2) n 2=Switch.two := p
  rw [Repeat.before,q,d,Repeat.packed]

end Field.Pair.Prime.Epoch.Half.Memory.Indexed
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
