import Rule30.CopperGuardPierCode

/-!
A station placed at an odd multiple of the head scale receives
its first armed heartbeat loss exactly when the specified ray
crosses zero. The observer is independent of the chosen scale.
-/
namespace Rule30.Copper.GuardPier
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue.Fast (Clock raw)
open Queue.Binary (age body)
open Queue.Flare (Base gate terminal Socket same inspect)
open Queue.Flare.Mill (slide slideRun)
open CTS (Program)
open Ruler (frame)
set_option maxRecDepth 8192
set_option Elab.async false
open Queue.Flare.Focus.Path (state live)
open Queue.Binary (elapsed Loaded Move parse)
open Queue.Flare.Focus (train)
open DoubleRelay.Bobbin
open GuardChime
open GuardPrompt (ray basis)

def rank (j : Nat) := 30+(j+1)
def post (p : Program) (j k : Nat) := scale p*2^(j+1)*(2*k+1)

variable (p : Program) (w : Word) (i : Int) (j : Nat)

def pin := place p w i (tick p w j) (GuardPrompt.ray p j)

theorem atRank (k : Nat) :
    post p j k=period p*(2^(rank j)*(2*k+1)) := by
  rw [post,rank,Nat.pow_add 2 30,scale,Nat.mul_assoc,Nat.mul_assoc,Nat.mul_assoc]

theorem sameTap : GuardPrompt.ray p j=tap p (rank j) := by
  have g := (master p).change (j+1)
  have d : (master p).row (2^(j+1))=(baseClock p).row (2^rank j) := by
    rw [phase,rank,Nat.pow_add 2 30]
    rfl
  rw [d] at g
  have f := (baseClock p).change (rank j)
  rcases Int.lt_trichotomy ((master p).tap (j+1)) ((baseClock p).tap (rank j)) with a|a|a
  · exact False.elim (f.1 (g.2 _ a))
  · exact a
  exact False.elim (g.1 (f.2 _ a))

structure Flight (d : Nat) : Prop where
  long : span p≤d
  cross : pin p w i j+↑d=0
  first : FirstAlarm p (load p (age 0 w) i) (tick p w j+d)

theorem launch (k : Nat) (l : span p+14≤rank j)
    (a : distance p (age 0 w)+tick p w j≤post p j k) :
    ∃d,Flight p w (↑(post p j k)) j d := by
  have m : 25≤rank j := by unfold rank;omega
  obtain ⟨_,u,v⟩ := deep p m
  obtain ⟨r,e⟩ := Nat.exists_eq_add_of_le a
  have q : distance p (age 0 w)+(tick p w j+r)=period p*(2^rank j*(2*k+1)) := by
    rw [←atRank,e,Nat.add_assoc]
  refine ⟨r+time p (rank j),by omega,?_,?_⟩
  · rw [pin,place,drift,sameTap]
    omega
  rw [atRank,←Nat.add_assoc]
  exact armed p m (by omega) q

end Rule30.Copper.GuardPier
