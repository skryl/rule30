import Rule30.DoubleRelayBobbinEightReturn
import Rule30.CompassSirenRetryTime
import Rule30.CompassQueueLampMark

/-! A pair of raw samples on one ordinary moving Queue orbit. The
source command count and the reader's authenticated opening supply
the coordinates. The reader still locates these openings externally. -/
namespace Rule30.DoubleRelay.Bobbin.Eight
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word line config)
open Ruler (frame)
set_option Elab.async false

def seed (n : Nat) := (Queue.code (program grow)).row (input n)
def panel := Queue.panel (program grow)
def Visit (n t u : Nat) := Siren.Visit (program grow) (seed n) t u
def moment (t u : Nat) := u+panel.P*Queue.skip (3*t) false
def sample (n t u : Nat) :=
  run (seed n) (moment t u) (panel.tap (3*t+1)+↑(moment t u))

theorem real {n t : Nat} (e : queue grow n t≠[]) : ∃u≥t,Visit n t u := by
  obtain ⟨u,h⟩ := Siren.complete (m:=t) (Queue.ready (program grow) (input n)) e
  exact ⟨u,(Siren.sound (Queue.ready _ _) h).1,h⟩

theorem row {n t u : Nat} (v : Visit n t u) :
    frame (seed n) u=panel.deck (3*t) (queue grow n t) := by
  have h : (CTS.initial (program grow) (input n)).phase=Queue.phase (program grow) 0 := by
    apply Fin.ext
    simp [CTS.initial,Queue.phase]
  rw [Visit,seed,Queue.encoded] at v
  have g := (Siren.Retry.elapsed h v).1
  rw [Nat.zero_add] at g
  rw [seed,Queue.encoded]
  exact g

theorem sampled {n t u : Nat} (v : Visit n t u) :
    sample n t u=true ↔ (queue grow n t).head?=some true := by
  change frame (seed n) (u+panel.P*Queue.skip (3*t) false) (panel.tap (3*t+1))=true ↔ _
  rw [Ruler.add,row v,Queue.Panel.deck,←Queue.Panel.after,
    Queue.Panel.clock,Queue.Lamp.head]

def Reads (n t : Nat) (b : Bool) (out : Word) :=
  (∃u≥t,Visit n t u) ∧ ∀u,Visit n t u →
    sample n t u=b ∧ ∃tail,queue grow n t=b::tail ∧
      queue grow n (t+1)=tail++(if sample n t u then out else [])

theorem read {n t : Nat} {b : Bool} {tail out : Word} (e : queue grow n t=b::tail)
    (f : queue grow n (t+1)=tail++(if b then out else [])) : Reads n t b out := by
  refine ⟨real (by rw [e];simp),fun u v => ?_⟩
  have x : sample n t u=b := by rw [Bool.eq_iff_iff,sampled v,e];simp
  rw [x]
  exact ⟨rfl,tail,e,f⟩

def Pair (n k : Nat) (b : Bool) :=
  Reads n (pin grow n k) b (input 2) ∧
  Reads n (readAt n k) b W

theorem both (n k : Nat) (h : 0<n) : Pair n k (decision grow n k) := by
  obtain ⟨a,b,_⟩ := switch grow n k (positive n k h)
  obtain ⟨_,c,d⟩ := repeated n k h
  exact ⟨read a b,read c d⟩

theorem ordered (n k : Nat) (h : 0<n) :
    pin grow n k<readAt n k ∧ readAt n k<pin grow n (k+1) := by
  have a := (boundary grow n k (positive n k h)).1
  have u := positive n k h
  rw [readAt,index,show pin grow n (k+1)=clock grow n (k+1)+(16*value grow n (k+1)-2) from rfl,
    value,expansion]
  omega

theorem arbitrary (f : Nat → Bool) (m : Nat) :
    ∃n,0<n ∧ n≤2^m ∧ ∀j<m,Pair n j (f j) := by
  obtain ⟨n,h,l,e⟩ := choose f m
  exact ⟨n,h,l,fun j a => by rw [←e _ a];exact both _ _ h⟩

theorem changing (n : Nat) (h : 0<n) (u p : Nat) (pos : 0<p) :
    ∃k≥u,∃b,Pair n k b ∧ Pair n (k+p) (!b) := by
  obtain ⟨k,l,e⟩ := aperiodic n h u p pos
  exact ⟨k,l,_,both n k h,by rw [←Bool.eq_not_of_ne e];exact both _ _ h⟩

end Rule30.DoubleRelay.Bobbin.Eight
