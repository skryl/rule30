import Rule30.MovingReelTransit

/-! The six cells consumed by every four-tick transfer come from
a single repetition of 1110. A fixed sensor reads an eight-periodic
trace throughout the long approach. -/
namespace Rule30.MovingReel
open CyclicScan
open ForwardLoom.Braid (view view_run)
open Routing.Op (LeftEq Pins recover ready)

def carrier : Row := fun i => decide (i%4≠3)

theorem carrier.period (t : Nat) (i j : Int) (e : i%4=j%4) :
    run carrier t i=run carrier t j := by
  induction t generalizing i j with
  | zero => rw [run,carrier,carrier,e]
  | succ t ih =>
    rw [run,step,step,ih (i-1) (j-1) (by omega),ih i j e,ih (i+1) (j+1) (by omega)]

theorem carrier.frame : hop.turn carrier=carrier := by
  have q : ∀ j : Fin 4,run carrier 4 (↑j.val-2)=carrier j.val := by decide +kernel
  funext i
  let k : Fin 4 := ⟨(i%4).toNat,by omega⟩
  have a : (k.val:Int)=i%4 := by change (((i%4).toNat:Int))=i%4;omega
  change run carrier 4 (i+↑(4:Nat)-↑(6:Nat))=carrier i
  rw [carrier.period 4 (i+↑(4:Nat)-↑(6:Nat)) (↑k.val-2) (by omega),q k]
  unfold carrier
  rw [show (k.val:Int)%4=i%4 by omega]

theorem carrier.present : hop.Present carrier := by
  have h : ∀ j : Fin 6,(29:Nat).testBit j.val=carrier (-6+↑j.val) := by decide +kernel
  exact fun j u => h ⟨j,u⟩

theorem conductor.pins (m : Nat) (y : Row) : Pins (conductor m y) (6*m) carrier := by
  induction m with
  | zero => intro i l u;omega
  | succ m ih =>
    rw [conductor.more,Nat.mul_succ,Nat.add_comm]
    obtain ⟨u,e⟩ := ready hop.safe (conductor m y)
    apply recover (n:=6*m) hop.safe u carrier.present
    rw [carrier.frame]
    exact fun i l r => (e i r).trans (ih i l r)

variable {x y : Row} {s : Register} {a : Bool} {m k : Nat}

theorem Wired.carrier (g : Wired x y m a s) (l : k≤m) :
    Pins (stroke x m k) (6*(m-k)) MovingReel.carrier := by
  intro i u v
  exact ((g.cross l).1 i v).trans (conductor.pins _ _ i u v)

theorem Wired.tone (g : Wired x y m a s) (u : Nat) (l : u<4) (b : 240+k≤m) :
    run x (11+4*k+u) (-948)=run MovingReel.carrier u (-948-relaySite (m-k)) := by
  have q : run (stroke x m k) u (-948-relaySite (m-k))=
      run MovingReel.carrier u (-948-relaySite (m-k)) := by
    apply light_cone
    intro i r t
    exact g.carrier (k:=k) (by omega) i (by unfold relaySite at *;omega)
      (by unfold relaySite at *;omega)
  rwa [stroke,Twin.after,view_run,view,←run_add,
    show relaySite (m-k)+(-948-relaySite (m-k))= -948 by omega] at q

theorem Wired.repeats (g : Wired x y m a s) (t : Nat) (u : t+1000≤receiveTime m) :
    run x (t+11) (-948)=run x (t+19) (-948) := by
  let k := t/4
  let r := t%4
  have b : 240+(k+2)≤m := by unfold k;unfold receiveTime at u;omega
  have l : r<4 := by unfold r;omega
  rw [show t+11=11+4*k+r by unfold k r;omega,show t+19=11+4*(k+2)+r by unfold k r;omega,
    g.tone _ l (by omega),g.tone _ l b]
  exact MovingReel.carrier.period _ _ _ (by unfold relaySite;omega)

end Rule30.MovingReel
