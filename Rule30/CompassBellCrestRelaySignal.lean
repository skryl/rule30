import Rule30.CompassBellCrestRelayMount

/-!
First alarm equivalence on every tape of the form (b01)+ c.
The first index in the proof is never supplied to the encoding
or the detector. There is no inverse preparation of the row.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Relay
open Pulse (Word)
open Queue.Flare
open Queue.Flare.Relay (target atStep Active)

def alarmTime (j : Nat) := 40+286*(j/3)

theorem pass {w : Word} {k : Nat} (h : ¬((data w k).1 || !(data w k).2)=true) :
    data w k=(false,true) := by
  generalize data w k=z at *
  rcases z with ⟨b,c⟩
  cases b <;> cases c <;> simp_all

variable (b : Bool) (v : Word) (c : Bool)

theorem called {i : Nat} (h : FaultAt b (v++[c]) i) :
    Cell (board (tape b v c)) (anchor (v.length+1+i))
      (data (tape b v c) i).1 (data (tape b v c) i).2 := by
  rw [←scale]
  apply selected
  · have e := within h
    rw [List.length_append,List.length_singleton] at e
    rwa [scale]
  intro k l
  exact pass (mt (copied b v c k).mp (h.2 k l))

theorem fired {i : Nat} (h : FaultAt b (v++[c]) i) :
    first (board (tape b v c)) (40+286*(v.length+1+i)) :=
  (called b v c h).report ((copied b v c i).mpr h.1)

theorem remains (h : Clear (v++[c])) :
    Socket (board (tape false v c)) (9+22*size (tape false v c)) ∧
    board (tape false v c) (terminal (9+22*size (tape false v c)))=true := by
  apply shielded
  intro k
  apply pass
  apply mt (copied false v c k).mp
  cases k
  · exact Bool.false_ne_true
  exact h _

theorem silent (h : Clear (v++[c])) : ¬rings (board (tape false v c)) :=
  (remains v c h).1.silent (remains v c h).2

theorem timing :
    (∃ j, FirstMark (tape b v c) j ∧ first (board (tape b v c)) (alarmTime j)) ∨
    ((∀ j, Active (atStep (tape b v c) j)) ∧ ¬rings (board (tape b v c))) := by
  rcases alternatives b (v++[c]) with ⟨e,h⟩|⟨i,h⟩
  · subst b
    exact .inr ⟨endless v c h,silent v c h⟩
  left
  refine ⟨_,generated b v c h,?_⟩
  rw [alarmTime,show (3*(v.length+1+i)+1)/3=v.length+1+i by omega]
  exact fired b v c h

theorem intrinsic :
    rings (code.row (tape b v c)) ↔
    Halts CTS.next target.marked (Queue.Flare.Relay.start (tape b v c)) := by
  rw [encoded]
  rcases timing b v c with ⟨j,h,v⟩|⟨h,v⟩
  · exact iff_of_true v.rings ⟨j,h.2⟩
  refine iff_of_false v ?_
  rintro ⟨j,q⟩
  exact (h j).2 q

theorem exact (t : Nat) :
    first (code.row (tape b v c)) t ↔
    ∃ j, FirstMark (tape b v c) j ∧ t=alarmTime j := by
  rw [encoded]
  rcases timing b v c with ⟨j,h,r⟩|⟨h,q⟩
  · constructor
    · exact fun g => ⟨j,h,g.unique r⟩
    rintro ⟨k,f,rfl⟩
    rcases Nat.lt_trichotomy j k with d|d|d
    · exact False.elim ((f.1 j d).2 h.2)
    · rwa [←d]
    exact False.elim ((h.1 k d).2 f.2)
  apply iff_of_false (fun f => q f.rings)
  rintro ⟨j,f,_⟩
  exact (h j).2 f.2

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Relay
