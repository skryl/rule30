import Rule30.WatchHeadForkRecord

/-! A repeated local read controlled by the freshly written pulse bit.
The parity survives beside the conditional result. The following tick
uses that result again. Both one-site diagnostics are independent of
the orbit used to establish the normal behavior. -/
namespace Rule30.HeadFork
open Packet Plan.Packed Ruler HeadChip
open HeadLift (beat drive Rail Quiet)
open Quad.Glider.Courier (Below pull paste)

def packet (b z : Bool) := join 1 6 (if b then 43 else 55) (marker z)

def Prepared (x : Row) (j : Int) (b z : Bool) :=
  Has x (j-10) 11 (packet b z)

variable {x : Row} {j : Int} {b z q : Bool} {n : Nat}

theorem Saved.emit (s : Saved x j b) (h : Countdown x j n q) :
    Prepared (frame x 1) j b (decide (n=0)) := by
  have u : Has (frame x 1) (j-10) 6 (if b then 43 else 55) :=
    (Quad.Glider.after s 1 (m:=6) (by decide)).replace (Nat.le_refl _)
      (by cases b <;> decide +kernel)
  exact u.append (by rw [show j-10+↑(6:Nat)=j-4 by omega];exact s.gate.switch h)

theorem Prepared.substitute (p : Prepared x j b z) (v : Bool) :
    Prepared (HeadGauge.substitute x j v) j b v := by
  have w : ∀ a u k : Bool,∀ i : Fin 11,
      (packet a k).testBit i.val=if i.val=9 then k else (packet a u).testBit i.val := by
    decide +kernel
  intro i l
  rw [w b z v ⟨i,l⟩,p _ l,HeadGauge.substitute]
  dsimp only
  simp only [show j-10+↑i=j-1 ↔ i=9 by omega]

theorem Prepared.transfer (p : Prepared x j b z) :
    frame x 4 (j-9)=b ∧ frame x 4 (j-8)=false ∧ frame x 4 (j-7)=(b || !z) := by
  have a : Quad.Glider.safe 11 (packet b z) 4 1=true := by cases b <;> cases z <;> decide +kernel
  have e := Quad.Glider.extend p a
  have f := e 1 (by decide)
  have g := e 2 (by decide)
  have h := e 3 (by decide)
  rw [show j-10+↑(1:Nat)=j-9 by omega] at f
  rw [show j-10+↑(2:Nat)=j-8 by omega] at g
  rw [show j-10+↑(3:Nat)=j-7 by omega] at h
  rw [←f,←g,←h]
  cases b <;> cases z <;> decide +kernel

theorem Prepared.consumed (p : Prepared x j b z) :
    frame x 5 (j-9)=(!b && !z) := by
  obtain ⟨u,v,w⟩ := p.transfer
  rw [show 5=4+1 by rfl,add,HeadGauge.tick,show j-9+1=j-8 by omega,
     show j-9+2=j-7 by omega,u,v,w]
  cases b <;> cases z <;> rfl

theorem Prepared.replaceResult (p : Prepared x j b z) (v : Bool) :
    let y := HeadGauge.substitute (frame x 4) (j-6) v
    frame y 1 (j-9)=(b ^^ v) := by
  obtain ⟨u,e,_⟩ := p.transfer
  dsimp only
  rw [HeadGauge.tick,show j-9+1=j-8 by omega,show j-9+2=j-7 by omega]
  simp [HeadGauge.substitute,u,e,show j-6-1=j-7 by omega,show j-9≠j-7 by omega,
    show j-8≠j-7 by omega]

theorem series (s : Saved x j false) (h : Countdown x j n q) (r : Nat) (l : r≤n) :
    let t := 15*r
    let p := decide (r%2=1)
    let z := decide (r=n)
    frame x t (j-6)=p ∧
    unit z (frame x (t+1)) (j-4) ∧
    frame x (t+5) (j-9)=p ∧
    frame x (t+5) (j-7)=(p || !z) ∧
    frame x (t+6) (j-9)=(!p && !z) := by
  obtain ⟨a,b⟩ := replay s h r l
  have c := a.gate.switch b
  have d := a.emit b
  rw [show decide (n-r=0)=decide (r=n) by apply decide_eq_decide.mpr;omega] at c d
  dsimp only
  rw [add x (15*r) 1,show 15*r+5=15*r+1+4 by omega,show 15*r+6=15*r+1+5 by omega,
    add x (15*r+1) 4,add x (15*r+1) 5,add x (15*r) 1]
  exact ⟨a.bit,c,d.transfer.1,d.transfer.2.2,d.consumed⟩

end Rule30.HeadFork
