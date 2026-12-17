import Rule30.BobbinEchoRelay

/-! Launch two holds two independent generated highs. Removing either high in the source forces exhaustion. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Echo
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Queue.Binary (age body)
open Queue.Tower.Sentry.Canal hiding First first
open Watched.Control.Motion.Vault.Ray (walk)
open Ruler (frame)
open Crossing (alarm reports pin due point physical)
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

variable {x y : Row} {w : Word} {i j k m n p r s t d : Nat}

def pair (a b : Bool) : Word :=
  [false,a,false,false,false,false,false,false,b,false,false]
def stop (a b : Bool) := if a then 14 else if b then 19 else 13

theorem together : Pin.tape 2=pair true true := by decide +kernel

theorem logical (a b : Bool) (w : Word) (h : line source w 2=pair a b) :
    ((a && b)=false → ∀ i,line source w i=[] ↔ stop a b≤i) ∧
    ((a && b)=true → Pops.Growing w) := by
  constructor
  · intro g
    let y := [false,false]++pair a b
    have q : line source y 2=pair a b ∧
        line source y (stop a b)=[] ∧ line source y (stop a b-1)≠[] ∧ 3≤stop a b := by
      unfold y
      cases a <;> cases b <;> first | contradiction | decide +kernel
    have u := Circuit.follows rfl (h.trans q.1.symm)
    obtain ⟨_,v,f,d⟩ := q
    have r := u (stop a b-2)
    have s := u (stop a b-3)
    rw [show 2+(stop a b-2)=stop a b by omega,v] at r
    rw [show 2+(stop a b-3)=stop a b-1 by omega] at s
    intro i
    constructor
    · intro e
      by_cases l : stop a b≤i
      · exact l
      exact False.elim (f (s.symm.trans (Hinge.blankAt e (by omega))))
    exact fun e => Hinge.blankAt r e
  intro g
  rw [Bool.and_eq_true] at g
  obtain ⟨rfl,rfl⟩ := g
  have u := Circuit.follows (x:=w) (y:=Pin.input true true) rfl (h.trans together.symm)
  intro t k
  obtain ⟨i,l,r⟩ := Pin.grows (t+2) k
  have e := u (i-2)
  rw [show 2+(i-2)=i by omega] at e
  exact ⟨i,by omega,by rw [e];exact r⟩

theorem lastHigh :
    Pin.tape 11=[false,false,false,true,false,false,false,false] := by decide +kernel

theorem sole (w : Word) (h : line source w 11=List.replicate 8 false) :
    line source w 19=[] ∧ line source w 18≠[] := by
  have h' : line source w 11=line source (List.replicate 19 false) 11 :=
    h.trans (by decide +kernel)
  have e := Circuit.follows rfl h'
  exact ⟨(e 8).trans (by decide +kernel),by rw [e 7];decide +kernel⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Echo
