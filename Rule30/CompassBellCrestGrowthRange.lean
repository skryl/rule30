import Rule30.CompassBellCrestGrowthSimulation

/-!
At a fixed input length one erased initial one can put the first
mark at many different generated symbols. The all-intact word
instead runs forever and grows without bound at every positive rate.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Growth
open Pulse (Word)
open Queue.Flare.Relay (copies count)

theorem rotate (q m : Nat) (w : Word) :
    Trip q (copies m++w) m (w++copies (m*(q+1))) := by
  induction m generalizing w with
  | zero => exact ⟨by simp [state,iterateSource,copies],fun _ h => by omega⟩
  | succ m ih =>
    have g : Trip q (copies (m+1)++w) 1 ((copies m++w)++copies (q+1)) :=
      step3 q true true _
    rw [List.append_assoc (copies m)] at g
    have d := g.extend (ih (w++copies (q+1)))
    rw [List.append_assoc,append,Nat.add_comm 1 m,Nat.add_comm (q+1),←Nat.succ_mul] at d
    exact d

def input (i m : Nat) := copies i++(false::false::true::copies m)
def rest (q i m : Nat) :=
  copies q++(copies (m*(q+1))++copies (i*(q+1)*(q+1)))
def command (q i m : Nat) := 3*(i+1+m+i*(q+1))+1
def date (q i m : Nat) := 11+286*((i+1+m+i)*(q+1))

theorem letters (i m : Nat) : (input i m).length=3*(i+1+m) := by
  rw [input,List.length_append,List.length_cons,List.length_cons,List.length_cons,count,count]
  omega

theorem through (q i m : Nat) :
    Trip q (input i m) (i+1+m+i*(q+1)) (false::true::rest q i m) := by
  have a := rotate q i (false::false::true::copies m)
  have b := step3 q false true (copies m++copies (i*(q+1)))
  have c := rotate q m (copies (i*(q+1))++(false::true::copies q))
  have d := rotate q (i*(q+1)) (false::true::(copies q++copies (m*(q+1))))
  have e := a.extend b
  rw [List.append_assoc (copies m)] at e
  have f := e.extend c
  rw [List.append_assoc (copies (i*(q+1)))] at f
  have h := f.extend d
  rw [show ((false::true::(copies q++copies (m*(q+1))))++copies (i*(q+1)*(q+1)))=
    false::true::rest q i m by simp [rest]] at h
  exact h

theorem produced (q i m : Nat) :
    Hit q (input i m) (command q i m) ∧
    (state q (input i m) (command q i m)).tape=true::rest q i m := by
  have h := through q i m
  constructor
  · exact h.hit (m:=0) (front q false (rest q i m))
  rw [command,h.after]
  rfl

theorem timed (q i m : Nat) :
    time q (input i m) (command q i m)=date q i m := by
  rw [command,time,atOne,Ribbon.clock,offset,letters,
    show 3*(i+1+m)/3=i+1+m by omega,Nat.min_eq_right (by omega)]
  unfold date
  rw [Nat.add_mul (i+1+m) i,Nat.mul_succ (i+1+m) q]
  omega

theorem marked (q i m : Nat) :
    Early.First ((code q).row (input i m)) 9 (date q i m) :=
  (exact ..).mpr ⟨_,(produced q i m).1,(timed ..).symm⟩

theorem silent (q m : Nat) :
    ¬Ribbon.trigger.eventually ((code q).row (copies (m+1))) := by
  intro h
  obtain ⟨j,p⟩ := (localized ..).mp h
  exact (live q m j).2 p

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Growth
