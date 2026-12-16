import Rule30.QueueVetoDualVeto

/-! Every negative ray above the cut is visited by a leading pair.
In particular this includes the rank M+1 tap. The visit occurs
strictly before the next actual command of a draining source. -/
namespace Rule30.QueueVeto.Frontier.Dual
open Rotor.Front.Pair.Compass hiding bit
open Queue.Tower.Sentry.Canal hiding first
open Queue.Fast (Clock Top)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body parse State Move)
open Ruler (frame)
open Pulse (Word)
open Copper.Pad (program first second)
open CyclicScan
open Parity (bit odd total)
open Repetition
open Uniform (epoch launch arrival instant slot)
open Uniform.Decoy (signalAt emptyAt)

variable (w : Word) (b : Bool)

theorem quietEdit (u : Nat) (i : Int) (a : 0<u) (d : u≤flight w.length)
    (l : -2*↑u≤i) (h : i≤ -2*↑u+1) (t : Nat) :
    ¬Watched.alarm.fires (trial w b u i t) := by
  let s := whenAt w.length u
  have f : s≤arrival w.length := by rw [timer];unfold s whenAt;omega
  have r : s≤date w.length := by unfold date;omega
  have g := follows w b u i
  obtain ⟨z,e⟩ := mount (fun v => later g _ v f) (guarded w b u i d l)
  rw [vetoed w b u i a d l h] at e
  by_cases c : t<s
  · rw [trial,Trace.edit,if_pos c]
    exact prior w b _ (by omega)
  have v := g (date w.length-s)
  rw [Nat.add_sub_of_le r] at v
  rw [v] at z e
  rw [show t=whenAt w.length u+(t-whenAt w.length u) by unfold s at *;omega,g]
  exact safety z (by omega) e _

def lag := reach (pin w b)
def visit := whenAt w.length (lag w b)
def headSpot := point w.length (visit w b) (pin w b)
def altered := trial w b (lag w b) (pin w b)

theorem near :
    0<lag w b ∧ lag w b≤flight w.length ∧
    -2*↑(lag w b)≤pin w b ∧ pin w b≤ -2*↑(lag w b)+1 := by
  have h := bounded w b
  have a := west w b
  unfold flight lag
  refine ⟨h.1,by omega,?_⟩
  unfold reach;omega

theorem window :
    signalAt w.length<visit w b ∧ visit w b<emptyAt w.length := by
  have e := Uniform.Decoy.timing w.length
  have q := bounded w b
  rw [twice] at q
  unfold visit whenAt lag
  omega

theorem sample :
    clean w b (visit w b) (headSpot w b)=bit w b := by
  obtain ⟨a,d,l,h⟩ := near w b
  exact pair w b _ a d _ l h

theorem vetoHead (t : Nat) : ¬Watched.alarm.fires (altered w b t) := by
  obtain ⟨a,d,l,h⟩ := near w b
  exact quietEdit w b _ _ a d l h t

theorem held (a : bit w b=false) (t : Nat)
    (g : signalAt w.length≤t) (z : t≤visit w b) :
    view w.length (clean w b) t (pin w b)=false := by
  have v := near w b
  have e : cut w.length≤pin w b := by unfold cut;omega
  rw [show t=signalAt w.length+(t-signalAt w.length) by omega,exposed _ _ _ _ e]
  have u := (advance (initial w b) (t-signalAt w.length)).1.1
  rw [a] at u
  apply u
  unfold lead
  unfold visit whenAt at z
  simp;omega

end Rule30.QueueVeto.Frontier.Dual
