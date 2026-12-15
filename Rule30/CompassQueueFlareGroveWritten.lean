import Rule30.CompassQueueFlareGroveContact

/-! The literal pin describes the appropriate position in the
actual list of appendants whenever the initial input has passed.
Every possible successful trial comes after that threshold. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Grove
open Pulse (Word)
open CTS (Program Config initial next halted)
open Focus.Path (state plus)
open Bell.Crest.Scan.Relay (tape Fault FaultAt Form FirstMark Clear scale size)
open Cut.Double (testAt deadline)

variable {d e i j k : Nat} {w v : Word}

def output (u : Word) (j : Nat) : Word :=
  let s := atStep u j
  if s.tape.head?=some true then program.rules s.phase else []

def written (u : Word) : Nat → Word
  | 0 => []
  | j+1 => written u j++output u j

theorem accounting (h : w.length=2^d) (a : Before d w j) :
    (atStep (input d w) j).tape=(input d w++written (input d w) j).drop j := by
  induction j with
  | zero => simp [atStep,state,initial,iterateSource,written]
  | succ j ih =>
    have e := a.past (show j≤j+1 by omega)
    specialize ih e
    have q := nonempty h e
    have l : j<(input d w++written (input d w) j).length := by
      apply Nat.gt_of_not_le
      exact fun r => q (ih.trans (List.drop_eq_nil_of_le r))
    rw [written,←List.append_assoc,List.drop_append_of_le_length (by omega),
      ←List.drop_drop,←ih,show atStep (input d w) (j+1)=next (atStep (input d w) j)
        from Focus.Path.successor ..,next,output]
    cases f : (atStep (input d w) j).tape with
    | nil => contradiction
    | cons b s => cases b <;> simp

theorem appended (h : w.length=2^d) (a : Before d w (stepAt k))
    (l : (input d w).length≤stepAt k) :
    (written (input d w) (stepAt k))[stepAt k-(input d w).length]?=
      some (!view d w (stepAt k) 10) := by
  have g := (literal h a).2.2.2
  rwa [accounting h a,List.head?_drop,List.getElem?_append_right l] at g

theorem successful (h : w.length=2^d) (f : First (input d w) j) :
    ∃ i, i<2^d ∧ j=stepAt (base d+i) ∧
      (input d w).length≤j ∧
      (written (input d w) j)[j-(input d w).length]?=some true ∧
      Cut.Double.Reports (code.row (input d w)) (testAt (base d+i)) := by
  rcases Grove.exact h with a|⟨i,l,p,r,_⟩
  · exact False.elim ((a.1 j).2 f.2)
  have b := Before.within (d:=d) (w:=w) (j:=j) f.1 p
  have c := Before.within (d:=d) (w:=w) (j:=stepAt (base d+i)) p.1 f
  have e : j=stepAt (base d+i) := by omega
  subst j
  have z := fresh d i h
  refine ⟨i,l,rfl,z,?_,r⟩
  have g := f.2.2
  rwa [accounting h f.1,List.head?_drop,List.getElem?_append_right z] at g

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Grove
