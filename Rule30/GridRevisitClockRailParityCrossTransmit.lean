import Rule30.GridRevisitClockRailParityCrossForward
import Rule30.GridRevisitClockRailParityCrossWire

/-!
From the rear decision and a positive front to a usable parity input.
Both outputs have exactly the same latency and high-order count.
-/
namespace Rule30.Grid.Revisit.ClockRail.Parity.Cross
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Race Growth
open Shadow.Control
open Counter (Window)
open Guard.Stable (segment)
set_option maxHeartbeats 4400000
set_option maxRecDepth 7000
set_option Elab.async false
open Opposed (Joint)

variable {x s : Tape} {n i j : Nat} {b : Bool}

theorem rotate (m : Nat) :
    train sourceClock [] m ++ incoming.take 61 =
      incoming.take 61 ++ train gateClock [] m := by
  induction m with
  | zero => simp [Twin.train]
  | succ m ih =>
    rw [Twin.train,Twin.train,List.append_assoc,ih,←List.append_assoc,
      show sourceClock++incoming.take 61=incoming.take 61++gateClock by rfl,
      List.append_assoc]

theorem phase (i : Nat) (l : 0<i) :
    past sourceClock (15*(i-1)+365) ++ (sourceClock++incoming.take 61)=
      past gateClock (15*i+426) := by
  unfold Twin.past Twin.part
  rw [show (15*(i-1)+365)%15=5 by omega,show (15*(i-1)+365)/15=i+23 by omega,
    show (15*i+426)%15=6 by omega,show (15*i+426)/15=i+28 by omega]
  rw [List.append_assoc,←List.append_assoc (train sourceClock [] (i+23)),
    show train sourceClock [] (i+23) ++ sourceClock=train sourceClock [] (i+24)
      from (append_train sourceClock (i+23) 1).symm,
    rotate,←List.append_assoc,show i+28=4+(i+24) by omega,append_train gateClock 4,
    ←List.append_assoc]
  rfl

theorem frontPart (hn : 2≤n) (p : 0<i) (h : Joint x n i j false)
    (w : Window x n 520 extension.testBit) :
    Primed (steps x 15) (n+520) sourceClock (15*(i-1)+365) lead ∧
    At (steps x 15) (n+520) sourceClock := by
  have v : At (steps x 15) n pulse := Renew.prefixTrain (r:=1) h.ahead p
  have r : Window (steps x 15) n 520 extension.testBit := by
    intro a l
    change drop (steps x 15) n a=_
    have z : trace (steps x 15) n 15=pulse := v
    rw [Repeat.before,z,Counter.fillLocalMany (x:=drop x n) (y:=extension.testBit) w _ a l]
    exact fixed.2 ⟨a,l⟩
  refine ⟨?_,fixed.sweep r v⟩
  exact Primed.advance (k:=i-1) hn Prefix.proof (Opposed.advance p h) r

theorem present (hn : 2≤n) (p : 0<i) (h : Joint (steps x 77) n i j false)
    (w : Window (steps x 77) n 520 extension.testBit) :
    Primed (steps x 16) (n+520) gateClock (15*i+426) lead ∧
    At (steps x 16) (n+520) gateClock := by
  have v : At (steps x 77) (n+520) (incoming.take 61++gateClock) := (past77 h w).1
  obtain ⟨e,q⟩ := At.take (a:=incoming.take 61) (b:=gateClock) v
  have a : passes (steps x 77) 61=steps x 16 := by
    rw [show (77:Nat)=16+61 by rfl,steps_add,reverse_cancel]
  rw [show (incoming.take 61).length=61 by rfl,a] at q
  have f := frontPart hn p h w
  have z := f.1.train
  have g := f.1.mark
  have t : steps (steps x 16) (15*i+426)=
      steps (steps (steps x 77) 15) (15*(i-1)+365) := by
    rw [←steps_add,←steps_add,←steps_add]
    apply congrArg (steps x)
    omega
  refine ⟨⟨rfl,(At.take (a:=gateClock.take 4) (b:=gateClock.drop 4) q).1,?_,?_⟩,q⟩
  · rw [t,←phase i p,show 15*i+426=15*(i-1)+365+(15+61) by omega,
      Profile.join,z,reverse_cancel,Profile.join,reverse_cancel]
    have u : trace (steps (steps x 77) 15) (n+520) 15=sourceClock := f.2
    have m : trace (steps x 77) (n+520) 61=incoming.take 61 := e
    rw [u,m]
  · rw [t]; exact g

end Rule30.Grid.Revisit.ClockRail.Parity.Cross
