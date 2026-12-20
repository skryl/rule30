import Rule30.LampStopCarrier29SelectTable

/-! Apply any number of equally spaced physical lookup tables on one finite row. -/
namespace Rule30.LampStop.Carrier29.Rearm.Select
open RingScan Carry
open Ruler (frame)
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel
open Grid.Revisit.Visit
open Quad.Pulse.Beat.Toggle (trit Shows)
open Quad.Pulse.Beat.Toggle.Meet

set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 2048

def cascade : List Table → Word
  | [] => empty
  | a::u => join a.code (cascade u)

def result : List Table → Nat → Nat
  | [],k => k
  | a::u,k => result u (a.lookup k).toNat

theorem stats (u : List Table) : (cascade u).size=3566*u.length ∧ (cascade u).time=2581*u.length := by
  induction u with
  | nil => exact ⟨rfl,rfl⟩
  | cons a u ih =>
    rw [cascade,join,List.length_cons]
    simp only [a.geometry.1,a.geometry.2,ih.1,ih.2]
    omega

theorem eval (u : List Table) (k : Nat) : (cascade u).action k=result u k := by
  induction u generalizing k with
  | nil => rfl
  | cons a u ih =>
    change (cascade u).action (a.code.action k)=result u (a.lookup k).toNat
    rw [ih,a.correct]

theorem together (u v : List Table) : cascade (u++v)=join (cascade u) (cascade v) := by
  induction u with
  | nil =>
    rw [List.nil_append,cascade,join,empty]
    simp only [Nat.zero_add]
    rfl
  | cons a u ih =>
    rw [List.cons_append,cascade,cascade,ih,join,join,join,join]
    simp only [Nat.add_assoc]

theorem checkpoint (w : List Bool) (u v : List Table) (a : Table) :
    frame (row w (cascade (u++a::v))) (Fan.base w+2581*(u.length+1))
        (1-↑(port w+3566*(u.length+1):Nat))=
      (!a.lookup (result u (w.count true))) := by
  have e := observe w (cascade (u++[a])) (cascade v) 0 (Nat.zero_le _)
  rw [←together,List.append_assoc,List.singleton_append,(stats _).1,(stats _).2,
      List.length_append,List.length_singleton,eval,show (29:Nat)*0=0 by decide,Nat.add_zero] at e
  rw [show result (u++[a]) (w.count true)=(a.lookup (result u (w.count true))).toNat by
    rw [←eval,together,←eval]
    change a.code.action ((cascade u).action (w.count true))=_
    rw [a.correct]] at e
  rw [e]
  cases a.lookup (result u (w.count true)) <;> rfl

end Rule30.LampStop.Carrier29.Rearm.Select
