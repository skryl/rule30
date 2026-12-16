import Rule30.PentaDrumCircuit

namespace Rule30.Penta.Drum
open Rule30.Two.Feedback
open Rule30.Two.Feedback.Five (Held Live packet load act eval)
open Five.Dwell (profile)
open HiddenTile.Ivy.Fifo (Word)
open Rail (Pair Frame Slot frame pair remove dual)
set_option Elab.async false
set_option maxRecDepth 4096
variable {x y : Row} {s t : Digit} {b c : Bool} {u v : Word}
variable {P : Tape} {L : List Slot}
open Cord (Ready runPlain record play plain symbol step tap)
variable {z : Slot} {p q : Pair}

theorem predecessor (P A : Tape) (n : Nat) (h : A.length+1≤n) :
    ∃j i,j<n ∧ i<P.length+3 ∧ arrival P A j i=n := by
  let r := n-(A.length+1)
  let d := P.length+3
  refine ⟨r/d,r%d,?_,Nat.mod_lt _ (by omega),?_⟩
  · have a := Nat.div_le_self r d
    unfold r at *
    omega
  have a := Nat.div_add_mod r d
  change A.length+1+d*(r/d)+r%d=n
  rw [Nat.add_assoc,a]
  unfold r
  omega

variable {r v : Nat → Core} {f g : Nat → Packet} {A : Tape}

theorem determined (a : Connected P A r f) (b : Connected P A v g) (n : Nat) :
    r n=v n ∧ f n=g n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    constructor
    · cases n with
      | zero => rw [a.boot,b.boot]
      | succ n =>
        obtain ⟨s,t⟩ := ih n (by omega)
        rw [a.clock,b.clock,s,t]
    apply Option.some.inj
    by_cases l : n<A.length+1
    · rw [a.initial n l,b.initial n l]
    obtain ⟨j,i,m,u,e⟩ := predecessor P A n (by omega)
    obtain ⟨s,t⟩ := ih j m
    rw [←e,a.line _ _ u,b.line _ _ u,s,t]


theorem follows (h : Connected P A r f) (n : Nat) :
    result P r f n=pulse P (start A) n := by
  obtain ⟨s,t⟩ := determined h (connected P A) n
  rw [measured,result,result,s,t]

theorem affine (p : Two.CM.Table) (σ : Two.CM.State)
    (h : Connected Rail.table (Rail.digits p σ) r f) :
    (∃j,result Rail.table r f j=true) ↔ Two.CM.Terminates p σ := by
  rw [←wiredMachine]
  exact exists_congr fun j => iff_of_eq (congrArg (·=true) (follows h j))


end Rule30.Penta.Drum
