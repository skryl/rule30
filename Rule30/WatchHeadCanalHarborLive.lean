import Rule30.WatchHeadCanalHarborResult

/-! Full source distinction for the singleton terminator
and an arbitrary positive number of Y records. The Y inputs
all share one physical board. X exhaustion at step 12 illustrates
what this first-pop detector misses. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Harbor
open Compass.Pulse (Word)
open ForwardLoom.Bobbin (Y consume)

theorem letters (n : Nat) :
    Unison.input (List.replicate n true)=ForwardLoom.Bobbin.copies Y n ++ [false] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,Unison.input,ForwardLoom.Bobbin.Fifo.load,List.flatMap_cons,
      List.append_assoc,←ForwardLoom.Bobbin.Fifo.load,←Unison.input,ih,ForwardLoom.Bobbin.copies,List.append_assoc]
    rfl

theorem stable (n : Nat) :
    consume (Unison.input (List.replicate (n+1) true))=
      Unison.input (List.replicate (n+1) true) := by
  rw [letters]
  conv => lhs;rw [ForwardLoom.Bobbin.copies,List.append_assoc,ForwardLoom.Bobbin.popY]
  rw [ForwardLoom.Bobbin.copies.back,List.append_assoc,List.append_assoc]
  rfl

theorem repeated (n k : Nat) :
    Unison.tape (List.replicate (n+1) true) (5*k)=Unison.input (List.replicate (n+1) true) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Unison.tape,Unison.tapeAt,ForwardLoom.Bobbin.five]
    exact (congrArg consume ih).trans (stable n)

theorem alive (n k : Nat) : Unison.tape (List.replicate (n+1) true) k≠[] := by
  intro h
  have v := (Unison.recurrent _ _ (k:=k) h (4*k)).1
  rw [show k+4*k=5*k by omega] at v
  have u := (repeated n k).symm.trans v
  rw [begins] at u
  contradiction

theorem restricted (n : Nat) :
    (reply true).eventually (clock (List.replicate n true)).x ↔
      ∃k,Unison.tape (List.replicate n true) k=[] := by
  rw [alarm,stops]
  constructor
  · exact fun h => ⟨1,h⟩
  rintro ⟨k,h⟩
  cases n with
  | zero => rfl
  | succ n => exact False.elim (alive n k h)

theorem misses :
    (∀k,Unison.tape [false] k=[] ↔ 12≤k) ∧
    ¬(reply true).eventually (clock [false]).x := by
  constructor
  · exact ForwardLoom.Bobbin.Logic.first (Unison.input [false]) (n:=11)
      (by decide +kernel) (by decide +kernel)
  rw [alarm,stops,empty]
  decide

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Harbor
