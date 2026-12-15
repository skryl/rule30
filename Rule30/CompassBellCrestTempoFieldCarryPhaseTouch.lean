import Rule30.CompassBellCrestTempoFieldCarryPhaseGlyph

/-! All diagnostic copies start from the ordinary row. The date
and site refer to the unmodified moving launch. The oscillator is
monitored continuously across the intervention. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Phase
open Pulse (Word)

def Touch (x : Row) (n t : Nat) (j : Int) (v : List Card) (q a b : Bool) :=
  j=slot n (job q b::v) ∧ ∃p,t=p+1100+delay a ∧ p+1668+time v=1668*n ∧
    Ready (run x p) n (job q b::v) a
def pulseAt (x : Row) (t : Nat) (j : Int) (e : Bool) := Duo.mark (run x t) (j-1094) e
def follow (x : Row) (t : Nat) (j : Int) (a e : Bool) :=
  run (pulseAt x t j e) (568-delay a)
def logAt (x : Row) (t : Nat) (j : Int) (e : Bool) (i : Nat) :=
  if i<t then run x i 2 else run (pulseAt x t j e) (i-t) 2

variable {x : Row} {n t : Nat} {j : Int} {v : List Card} {q a b : Bool}

theorem Touch.response (h : Touch x n t j v q a b) (e : Bool) :
    sense (pulseAt x t j e) j=(q,a^^e,(job q b).fresh) ∧
    Ready (follow x t j a e) n v ((job q b).output (a^^e)) := by
  obtain ⟨l,p,rfl,_,g⟩ := h
  have s : StageAt (run (run x p) 1100) (j-1182) (build n v) q a b := by
    rw [l]
    exact (installed g).stage
  have z : pulseAt x (p+1100+delay a) j e=
      alter (run (run x p) 1100) (j-1182) a e := by
    rw [pulseAt,alter,run_add,run_add,show j-1182+88=j-1094 by omega]
  rw [follow,z]
  constructor
  · have y := s.read e
    rwa [show j-1182+1182=j by omega] at y
  have r : j-1181=slot n v := by rw [l,prior]
  obtain ⟨d,u,w⟩ := s.finish e
  rw [show j-1182+1=slot n v by omega] at w
  refine ⟨w,fun i hi => ?_⟩
  by_cases low : i<j-1182
  · exact d i low
  rw [show i=slot n v-1 by omega,shielded,←r,show j-1181-1=j-1182 by omega,u]

theorem Touch.finish (h : Touch x n t j v q a b) (e : Bool) :
    End (run (pulseAt x t j e) (1668*n-t)) n
      (eval v ((job q b).output (a^^e))) := by
  have z := (h.response e).2.finish
  obtain ⟨_,p,d,l,_⟩ := h
  have := date a
  rwa [follow,←run_add,show 568-delay a+time v=1668*n-t by omega] at z

theorem Touch.clock (h : Touch x n t j v q a b) (e : Bool) :
    FieldBeat.clock (logAt x t j e) (dateAt n) (eval v ((job q b).output (a^^e))) := by
  have ordinary := h.finish false
  have edited := h.finish e
  obtain ⟨l,p,r,d,_⟩ := h
  have := date a
  have ht : t≤1668*n := by omega
  rw [pulseAt,Duo.mark,if_neg (by decide),←run_add,Nat.add_sub_of_le ht] at ordinary
  apply full ordinary edited
  · intro i hi
    rw [logAt]
    split
    · rfl
    rw [pulseAt,Duo.remote _ _ _ _ (by rw [l,slot,tapPosition];omega),
      ←run_add,Nat.add_sub_of_le (by omega)]
  intro i
  rw [logAt,if_neg (by omega),←run_add,show 1668*n+i-t=1668*n-t+i by omega]

theorem Touch.launch (h : Touch x n t j v q a b) :
    Contacts (run x (t-delay a)) (j-1100) a (job q b).fresh ∧
    run x (t-delay a) (j-1063)=(!a) ∧
    run x t (j-1067+↑(delay a))=(job q b).fresh := by
  obtain ⟨rfl,p,rfl,_,g⟩ := h
  have z := installed g
  rw [Nat.add_sub_cancel,run_add x (p+1100),run_add]
  exact ⟨z.contacts,z.cells false⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Phase
