import Rule30.PentaTollResume
import Rule30.PentaTollContinue

/-! All histories, even the edited diagnostic, admit every
subsequent turn. The edited verdict comes from the same detectors. -/
namespace Rule30.Penta.Toll.Fork
open Rule30.Penta.Splice.Chime (Source)
open Rule30.Penta.Splice.Signal (bit update clear)
open Rule30.Penta.Splice.Signal.Fork (rerun tally setNow early counted)
open Rule30.HiddenTile.Holly.Home (period)
open Source (program board state runs start)
open Gate (phase)
set_option Elab.async false
variable {u : Source} {d c : Bool} {i k t : Nat}

def replay (u : Source) (d : Bool) (i : Nat) (c : Bool) (k : Nat) :=
  phase (rerun u d i c k)

def movie (u : Source) (d : Bool) (i : Nat) (c : Bool) :=
  film (board u d) i c

theorem same (h : u.Clear d i) (a : k≤i) (c : Bool) :
    replay u d i c k=phase (some (u.tape.stateAt d k)) := by
  have q : ¬tally u d i c k=true := by
    intro e
    obtain ⟨j,l,g⟩ := (counted ..).mp e
    rw [early h (by omega)] at g
    contradiction
  rw [replay,rerun,if_neg q,Splice.Chime.Edit.same a]

theorem script (h : u.Clear d i) (c : Bool) :
    Override (program u) (state u d) (replay u d i c) i c := by
  refine ⟨runs u d,?_,⟨update u i,bit u i,u.tape.stateAt d i,rfl,?_,?_⟩,?_⟩
  · intro k l
    rw [same h l,state,clear (show u.Clear d k from fun j a => h j (by omega))]
  · rw [state,clear h]
  · rw [replay,setNow h]
  intro k l
  rw [replay,replay,Splice.Signal.Fork.later l]
  exact Gate.carries _ _ _

theorem screen (h : u.Clear d i) (c : Bool) :
    Screen (movie u d i c) (fun k => replay u d i c (k+1)) :=
  (script h c).screen (start u d)

theorem alarms (h : u.Clear d i) (c : Bool) (t : Nat) :
    (∃k,t=anchor k ∧ replay u d i c (k+1)=2) ↔
      ∃j,t=anchor (i+j) ∧ CTS.halted (Continue.resume u i c (2*j)) := by
  constructor
  · rintro ⟨k,rfl,g⟩
    by_cases q : k<i
    · rw [same h (by omega),Gate.atTwo] at g;contradiction
    refine ⟨k-i,by rw [show i+(k-i)=k by omega],(Continue.empty h c _).mp ?_⟩
    rw [show i+1+(k-i)=k+1 by omega]
    exact g
  rintro ⟨j,rfl,g⟩
  refine ⟨i+j,rfl,?_⟩
  rw [replay,show i+j+1=i+1+j by omega]
  exact (Continue.empty h c j).mpr g

theorem reports (h : u.Clear d i) (c : Bool) (t : Nat) :
    let m := movie u d i c
    (plate.fires (m t) ↔ ∃j,t=anchor (i+j) ∧ CTS.halted (Continue.resume u i c (2*j))) ∧
    (matchAt m t ↔ plate.fires (m t)) ∧ (sparse m t ↔ plate.fires (m t)) := by
  have q := (script h c).spatial (start u d) t
  exact ⟨q.trans (alarms h c t),((screen h c).vertical t).trans q.symm,
    ((screen h c).taps t).trans q.symm⟩

end Rule30.Penta.Toll.Fork
