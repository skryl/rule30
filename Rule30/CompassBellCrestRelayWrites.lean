import Rule30.CompassBellCrestRelaySimulation

/-!
Track the actual appendants. There is one two-bit write per initial
block, and no initial letter remains at the first marked command.
The location of that generated one in the write history is 3*i.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Relay
open Queue.Flare.Relay (atStep target program oneMore WritesPair)
open Pulse (Word)

def output (w : Word) (j : Nat) : Word :=
  let s := atStep w j
  if s.tape.head?=some true then program.rules s.phase else []

def written (w : Word) : Nat → Word
  | 0 => []
  | j+1 => written w j++output w j

variable {w : Word} {j : Nat}

theorem accounting (a : Form w) (h : Before w j) :
    (atStep w j).tape=(w++written w j).drop j := by
  induction j with
  | zero => simp [atStep,written,iterateSource,Queue.Flare.Relay.start,CTS.initial]
  | succ j ih =>
    have e := h.take (show j≤j+1 by omega)
    specialize ih e
    have y := nonempty a e
    have z : j<(w++written w j).length := by
      by_cases r : j<(w++written w j).length
      · exact r
      exact False.elim (y (ih.trans (List.drop_eq_nil_of_le (by omega))))
    rw [written,←List.append_assoc,List.drop_append_of_le_length (by omega),
      ←List.drop_drop,←ih,show atStep w (j+1)=CTS.next (atStep w j) by
        rw [atStep,oneMore];rfl]
    rw [CTS.next,output]
    cases v : (atStep w j).tape with
    | nil => contradiction
    | cons b u => cases b <;> simp

theorem produced (b : Bool) (v : Word) (c : Bool) {i : Nat}
    (f : FaultAt b (v++[c]) i) :
    let w := tape b v c
    let k := 3*(v.length+1+i)+1
    (atStep w k).tape=(written w k).drop (3*i) ∧
      (written w k)[3*i]?=some true := by
  have g := generated b v c f
  have a : Form (tape b v c) := ⟨_,_,_,rfl⟩
  have q := accounting (j:=3*(v.length+1+i)+1) a (fun j l => (g.1 j l).2)
  dsimp only
  have y := List.drop_append (l₁:=tape b v c)
    (l₂:=written (tape b v c) (3*(v.length+1+i)+1)) (3*i)
  rw [lengths,show 3*(v.length+1)+1+3*i=3*(v.length+1+i)+1 by omega] at y
  rw [y] at q
  refine ⟨q,?_⟩
  have z := g.2.2
  rwa [q,List.head?_drop] at z

private theorem third (v w : Word) (i : Nat) (h : i<v.length) :
    (blocks v++w)[3*i+2]?=some true := by
  induction v generalizing i with
  | nil => simp at h
  | cons b v ih =>
    cases i with
    | zero => rfl
    | succ i =>
      rw [List.length_cons] at h
      rw [show 3*(i+1)+2=3*i+2+3 by omega]
      exact ih _ (by omega)

theorem writes (b : Bool) (v : Word) (c : Bool) (i : Nat) (e : i≤v.length) :
    WritesPair (atStep (tape b v c) (3*i+2)) := by
  have a : Form (tape b v c) := ⟨_,_,_,rfl⟩
  have g : Before (tape b v c) (3*i+2) := by
    intro j l
    rcases alternatives b (v++[c]) with ⟨z,h⟩|⟨k,h⟩
    · subst b;exact (endless v c h _).2
    exact ((generated b v c h).1 _ (by omega)).2
  constructor
  · rw [accounting a g,List.head?_drop,List.getElem?_append_left (by rw [lengths];omega)]
    exact third (b::v) [c] _ (by simp;omega)
  have z := phaseAt a g
  change (if (atStep (tape b v c) (3*i+2)).phase.val=2 then [false,true] else [true])=_
  rw [if_pos (by omega)]

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Relay
