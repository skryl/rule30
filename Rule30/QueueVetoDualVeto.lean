import Rule30.QueueVetoDualNormal

/-! Either of the two leading sites can veto the alarm. On the live
branch a one-cell change at either site leaves the receiver quiet. -/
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

private theorem carry {x : Row} {j : Int} (d : Nat) (g : x j=true)
    (h : ∀ i≥j-2*↑d, i<j → x i=false) :
    frame x d (j-2*↑d)=true := by
  let y : Row := fun i => if j-2*↑d≤i then x i else false
  have v : First y j := by
    constructor
    · intro i l
      rw [show y i=(if j-2*↑d≤i then x i else false) from rfl]
      split
      · exact h _ (by omega) l
      rfl
    unfold y
    rw [if_pos (by omega),g]
  have e : ∀ i≥j-2*↑d, y i=x i := by intro i m;exact if_pos m
  rw [←Ruler.same e _ _ (Int.le_refl _)]
  exact (advance v d).1.2

theorem travel (x : Row) (n d : Nat) (p : Int) (e : cut n=p-2*↑d)
    (m : ∀ i≥cut n, i<p → x i=false) (g : (x p || x (p+1))=true) :
    amount (frame x d) n=true := by
  rw [amount]
  cases a : x p
  · rw [a,Bool.false_or] at g
    have q := carry d g (by
      intro i l z
      by_cases f : i=p
      · rw [f,a]
      exact m _ (by omega) (by omega))
    rw [show cut n+1=p+1-2*↑d by omega,q,Bool.or_true]
  rw [e,carry d a (by rwa [←e]),Bool.true_or]

def whenAt (n u : Nat) := signalAt n+u

variable (w : Word) (b : Bool) (u : Nat) (i : Int)

def trial := Trace.edit (boot w b) (whenAt w.length u) (point w.length (whenAt w.length u) i)

theorem follows (t : Nat) : trial w b u i (whenAt w.length u+t)=
    run (trial w b u i (whenAt w.length u)) t := by
  simp only [trial,Trace.edit,if_neg (show ¬whenAt w.length u+t<whenAt w.length u by omega),
    Nat.lt_irrefl,if_false,Nat.add_sub_cancel_left,Nat.sub_self,run]

theorem changed (j : Int) :
    view w.length (trial w b u i) (whenAt w.length u) j=
    if j=i then !(view w.length (clean w b) (whenAt w.length u) j)
    else view w.length (clean w b) (whenAt w.length u) j := by
  rw [view,trial,Trace.edit,if_neg (by omega),Nat.sub_self,run]
  by_cases e : j=i
  · rw [e,if_pos rfl,Duet.change.bit,Bool.xor_true];rfl
  rw [if_neg e,Duet.change.other _ _ _ (by unfold point;omega)]
  rfl

theorem guarded (d : u≤flight w.length) (l : -2*↑u≤i) :
    Loaded (view w.length (trial w b u i) (arrival w.length)) (cut w.length) := by
  have h : arrival w.length=whenAt w.length u+(flight w.length-u) := by
    rw [timer,whenAt];omega
  have q := tray w b
  rw [h,flow w.length (follows w b u i)]
  have g (t : Nat) : clean w b (whenAt w.length u+t)=run (clean w b (whenAt w.length u)) t :=
    run_add ..
  rw [h,flow w.length g] at q
  constructor
  intro k f
  rw [←q.lower _ f,frame,frame]
  apply light_cone
  intro j _ z
  rw [changed,if_neg (by unfold cut at f;omega)]

theorem vetoed (a : 0<u) (d : u≤flight w.length) (l : -2*↑u≤i) (h : i≤ -2*↑u+1) :
    amount (view w.length (trial w b u i) (arrival w.length)) w.length=true := by
  have e : arrival w.length=whenAt w.length u+(flight w.length-u) := by
    rw [timer,whenAt];omega
  rw [e,flow w.length (follows w b u i)]
  apply travel _ _ _ (-2*↑u) (by unfold cut;omega)
  · intro j m z
    rw [changed,if_neg (by omega)]
    exact blank _ _ _ _ m z
  rw [changed,changed,whenAt,pair _ _ _ a d _ (by omega) (by omega),
    pair _ _ _ a d _ (by omega) (by omega)]
  split <;> split <;> first | omega | cases bit w b <;> rfl

end Rule30.QueueVeto.Frontier.Dual
