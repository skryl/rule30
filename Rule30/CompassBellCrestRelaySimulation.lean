import Rule30.CompassBellCrestRelayRead

/-!
An ordinary Simulation on the restricted input family. Three commands
take 286 ticks on every tape, including the infinite silent run.
Contacts are part of the state comparison, never a control input.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Relay
open Queue.Flare
open Queue.Flare.Relay (Active atStep target program oneMore)
open Pulse (Word)

def alarm : Detector := ⟨-2,[false,false,true,true],by decide⟩

theorem literal (x : Row) : alarm.fires x ↔ lit x := by
  constructor
  · intro h
    exact ⟨h ⟨0,by decide⟩,h ⟨1,by decide⟩,h ⟨2,by decide⟩,h ⟨3,by decide⟩⟩
  rintro ⟨a,b,c,d⟩ ⟨i,l⟩
  change i<4 at l
  match i with
  | 0 => exact a
  | 1 => exact b
  | 2 => exact c
  | 3 => exact d
  | _+4 => omega

def stamp (j : Nat) := 286*(j/3)+22*(j%3)
def scene (w : Word) (j : Nat) := run (code.row w) (stamp j)

theorem strobe (k : Nat) : stamp (3*k+1)=listen k := by unfold stamp listen;omega

theorem gap (j : Nat) :
    stamp j+22≤stamp (j+1) ∧ stamp (j+1)≤stamp j+242 := by
  unfold stamp;omega

theorem ordered {i j : Nat} (h : i<j) : stamp i<stamp j := by
  unfold stamp;omega

variable {w : Word} {j : Nat}

theorem Before.take (h : Before w j) {i : Nat} (l : i≤j) : Before w i :=
  fun k e => h k (by omega)

theorem Before.next (h : Before w j) (q : ¬target.marked (atStep w j)) :
    Before w (j+1) := by
  intro i l
  by_cases z : i=j
  · rw [z];exact q
  exact h _ (by omega)

theorem nonempty (f : Form w) (h : Before w j) : (atStep w j).tape≠[] := by
  obtain ⟨b,v,c,rfl⟩ := f
  rcases timing b v c with ⟨k,m,_⟩|⟨u,_⟩
  · rcases Nat.lt_or_eq_of_le (earlier h m) with a|a
    · exact (m.1 _ a).1
    subst k
    intro e
    have q := m.2.2
    rw [e] at q;contradiction
  exact (u _).1

theorem phaseAt (f : Form w) (h : Before w j) : (atStep w j).phase.val=j%3 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have q := h.take (show j≤j+1 by omega)
    have g := nonempty f q
    specialize ih q
    rw [atStep,oneMore]
    change (CTS.next (atStep w j)).phase.val=_
    rw [CTS.next]
    split
    · contradiction
    change ((atStep w j).phase.val+1)%3=_
    rw [ih];omega

theorem head {k : Nat} (f : Form w) (h : Before w (3*k+1)) :
    (atStep w (3*k+1)).tape.head?=some (!scene w (3*k+1) 12) := by
  have q := (checked f h).2.2
  have p : (atStep w (3*k+1)).phase=target.mark := by
    apply Fin.ext
    change (atStep _ _).phase.val=1
    rw [phaseAt f h];omega
  rw [Plan.Target.marked,and_iff_right p] at q
  rw [scene,strobe]
  cases e : run (code.row w) (listen k) 12
  · exact q.mp e
  have a := nonempty f h
  cases u : (atStep w (3*k+1)).tape with
  | nil => contradiction
  | cons b v =>
    cases b
    · rfl
    have z := q.mpr (by rw [u];rfl)
    rw [e] at z;contradiction

theorem clearUntil (f : Form w) (h : Before w j) (t : Nat) (l : t<stamp j) :
    ¬alarm.fires (run (code.row w) t) := by
  obtain ⟨b,v,c,rfl⟩ := f
  rw [literal,encoded]
  rcases timing b v c with ⟨k,m,p⟩|⟨_,u⟩
  · have a := earlier h m
    have d : k%3=1 := by
      have r : Before (tape b v c) k := fun i hi => (m.1 i hi).2
      rw [←phaseAt ⟨_,_,_,rfl⟩ r]
      exact congrArg Fin.val m.2.1
    exact p.2 _ (by unfold alarmTime stamp at *;omega)
  exact fun q => u ⟨_,q⟩

def sim : Simulation (@CTS.next program) target.marked alarm where
  Rel s x := ∃ w j, Form w ∧ Before w j ∧ s=atStep w j ∧ x=scene w j
  finish := by
    rintro _ _ ⟨w,j,f,h,rfl,rfl⟩ m
    have d : j%3=1 := by rw [←phaseAt f h];exact congrArg Fin.val m.1
    obtain ⟨k,rfl⟩ : ∃ k,j=3*k+1 := ⟨j/3,by omega⟩
    refine ⟨18,?_⟩
    rw [literal,scene,strobe]
    exact ((readout f h).mpr m).1
  advance := by
    rintro _ _ ⟨w,j,f,h,rfl,rfl⟩ m
    have d := (gap j).1
    refine ⟨stamp (j+1)-stamp j,by omega,⟨w,j+1,f,h.next m,?_,?_⟩,?_⟩
    · rw [atStep,atStep,oneMore]
    · rw [scene,scene,←run_add,Nat.add_sub_of_le (by omega)]
    intro t l
    rw [scene,←run_add]
    exact clearUntil f (h.next m) _ (by omega)

theorem initial (f : Form w) : sim.Rel (CTS.initial program w) (code.row w) :=
  ⟨w,0,f,fun _ l => by omega,rfl,rfl⟩

theorem localized (f : Form w) :
    alarm.eventually (code.row w) ↔ Halts CTS.next target.marked (CTS.initial program w) :=
  (sim.correct (initial f)).symm

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Relay
