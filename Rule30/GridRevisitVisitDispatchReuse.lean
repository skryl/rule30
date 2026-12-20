import Rule30.GridRevisitVisitDispatchCycle
import Rule30.BobbinRelayRecFront

/-!
The high output becomes the high operand of the next two launches. A single physical replacement of that output sets both later high reads, then participates in the next carry. It changes no earlier-ray argument or low operand.
-/
namespace Rule30.Grid.Revisit.Visit
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open TwentyThree.ArrayBit.Parallel.Ripple (history)
open Arithmetic (Unitriangular Transform)
set_option maxHeartbeats 13000000
set_option maxRecDepth 8000
set_option Elab.async false

namespace Dispatch

variable {a j k t r : Nat} {v : Bool}

def replaceAt (a t : Nat) (v : Bool) :=
  Rec.trial (stock a) t (↑t-35) v

def observe (a t : Nat) (v : Bool) (u r : Nat) :=
  run (replaceAt a t v) (u-t) (↑u-↑r)

theorem edgeAction (a t u : Nat) (v : Bool) (l : t≤u) :
    observe a t v u 35=(v ^^ strip a t 35 ^^ strip a u 35) ∧
    ∀r<35,observe a t v u r=strip a u r := by
  by_cases e : v=strip a t 35
  · have m : replaceAt a t v=run (stock a) t := by
      funext p
      rw [replaceAt,Rec.trial]
      split
      · subst p;exact e
      rfl
    simp only [observe,m,←run_add,Nat.add_sub_of_le l]
    rw [e,Bool.xor_self,Bool.false_xor]
    exact ⟨rfl,fun _ _ => rfl⟩
  have w : v=(!strip a t 35) := by
    cases v <;> cases d : strip a t 35 <;> simp_all
  have h := Rec.front (stock a) t (↑t-35) (u-t)
  dsimp only at h
  rw [show ↑t-35+↑(u-t:Nat)=(↑u:Int)-35 by omega,Nat.add_sub_of_le l] at h
  rw [w]
  constructor
  · rw [show (!strip a t 35 ^^ strip a t 35)=true by cases strip a t 35 <;> rfl,
      Bool.true_xor]
    exact h.1
  intro r m
  exact h.2 _ (by omega)

theorem reused (h : a+17+j=sum true k) :
    let u := time (j+2103)+23
    let m := j+8192
    let n := m+2103
    strip a u 35=odd ((k+1)/2) ∧
    strip a (time m+21) 35=strip a u 35 ∧
    strip a (time n+21) 35=strip a u 35 ∧
    strip a (time n+23) 35=(strip a u 35 ^^ odd (k+1)) := by
  dsimp only
  obtain ⟨_,p,f⟩ := successive h
  have q := (successive (a:=a) (j:=j+8192) (k:=k+1) (by unfold sum at *;omega)).2.1
  rw [p.highOut,f.high,q.high,q.highOut,(arithmetic (k+1) false).2]
  simp [Bool.toNat]

theorem write (h : a+17+j=sum true k) (v : Bool) :
    let u := time (j+2103)+23
    let m := j+8192
    let n := m+2103
    observe a u v (time m+21) 35=v ∧
    observe a u v (time n+21) 35=v ∧
    observe a u v (time n+23) 35=(v ^^ odd (k+1)) ∧
    observe a u v (time m+10) 13=true ∧
    observe a u v (time n+10) 13=false ∧
    observe a u v (time n+20) 33=odd (k+1) := by
  dsimp only
  let u := time (j+2103)+23
  let m := j+8192
  let n := m+2103
  have z (t : Nat) (l : u≤t) := edgeAction a u t v l
  obtain ⟨_,r,s,d⟩ := reused h
  have p := (successive h).2.2
  have q := (successive (a:=a) (j:=m) (k:=k+1) (by unfold m sum at *;omega)).2.1
  have low (w : Nat) : u≤time (m+w) := by unfold u m time;omega
  have l : u≤time m := low 0
  have e : u≤time n := low 2103
  rw [(z (time m+21) (by omega)).1,(z (time n+21) (by omega)).1,
    (z (time n+23) (by omega)).1,(z (time m+10) (by omega)).2 13 (by decide),
    (z (time n+10) (by omega)).2 13 (by decide),
    (z (time n+20) (by omega)).2 33 (by decide)]
  rw [p.argument,q.argument,q.low,r,s,d]
  unfold u
  cases v <;> cases strip a (time (j+2103)+23) 35 <;> cases odd (k+1) <;> decide

end Dispatch

end Rule30.Grid.Revisit.Visit
