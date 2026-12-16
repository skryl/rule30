import Rule30.DrumPitchLogicNineRoute
import Rule30.PentaTollSwiftFlow

/-! Convert the nine raw data lamps per slot into the three labelled
Triad taps. Only the correctness proof uses the labels. Neither the
line nor the report reader receives a list of eligible dates. -/
namespace Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Radix
open Penta Penta.Toll
open Penta.Toll.Swift.Nine (Code)
open Triad (Token)
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

def digit : Swift.Kind → Mode
  | .skip => 0
  | .oneLow => 1
  | .oneHigh => 2
  | .choose => 3
  | .triple => 4
  | .stop => 5

theorem digits (m : Swift.Kind) (q b : Bool) :
    let u := Duplex.mk b q
    send (digit m) u 0=m.first.early (q,b) ∧
    send (digit m) u 1=m.first.late (q,b) ∧
    send (digit m) u 2=m.second.late (q,b) ∧
    ((digit m)==5)=(m==.stop) := by
  cases m <;> cases q <;> cases b <;> decide

variable {Q : Type} (p : Counter.Program Q) (c : Code (Token Q))
    (s : Two.Config Q) (f : Stream)

def header : Header (Token Q) := fun a =>
  (digit (Swift.panel p a).mode,Triad.toggle p a)

def flow : Swift.Flow Q :=
  ⟨p,s,3,c.address,c.target,incoming f,tap c f,phase (program c (header p)) f,fun j => alarm f j 0⟩

def Linked := ∀a i,c.edge a i=(Swift.panel p a).atIndex i
def Running := Runs c (header p) (Triad.beginAt s) f

theorem delta (j : Nat) :
    Pitch.shift p ((flow p c s f).phase j) ((flow p c s f).inlet j)=(flow p c s f).phase (j+1) := by
  simp only [Swift.Flow.inlet,Eye.names,flow,phase,program,header,incoming,Pitch.shift]
  cases (f j).2 <;> rfl

theorem word (l : Linked p c) (j : Nat) :
    (flow p c s f).gave (3*j) 3=
      let v := Swift.panel p (c.address j)
      Pitch.strip [Swift.lit v.a (tap c f (3*j)),Swift.lit v.b (tap c f (3*j+1)),
        Swift.lit v.c (tap c f (3*j+2))] := by
  unfold Linked at l
  have r : (3*j+1+1)/3=j := by omega
  have t : (3*j+1+1)%3=2 := by omega
  simp only [Swift.Flow.gave,flow,Eye.record,Pitch.slide,Eye.names,Code.target,r,t,
    show 3*j/3=j by omega,show 3*j%3=0 by omega,show (3*j+1)/3=j by omega,
    show (3*j+1)%3=1 by omega,l]
  rfl

variable {p c s f}

theorem Running.wrote (h : Running p c s f) (l : Linked p c) (j : Nat) :
    (flow p c s f).gave (3*j) 3=
      Pitch.emit p ((flow p c s f).phase j) ((flow p c s f).inlet j) := by
  have a := Runs.bit h j 0 (by decide)
  have b := Runs.bit h j 1 (by decide)
  have d := Runs.bit h j 2 (by decide)
  have z := digits (Swift.panel p (c.address j)).mode (phase (program c (header p)) f j) (incoming f j)
  simp only [Nat.add_zero,header] at a b d z
  rw [word p c s f l,a,b,d,z.1,z.2.1,z.2.2.1]
  exact Swift.outputs p (c.address j) (phase (program c (header p)) f j) (incoming f j)

theorem Running.report (h : Running p c s f) (j : Nat) :
    Pitch.alarm p ((flow p c s f).phase j) ((flow p c s f).inlet j)=alarm f j 0 := by
  have a := (Line.lamps h j 0 (by decide)).2
  have b := (digits (Swift.panel p (c.address j)).mode false false).2.2.2
  have e := Swift.sign p (c.address j)
  rw [Swift.rule] at e
  simp only [program,header,flag,b,e,beq_self_eq_true,Bool.true_and,
    (by decide : ∀b q,front (Duplex.mk b q)=b),
    (by decide : ∀b q,rear (Duplex.mk b q)=q)] at a
  rw [a]
  simp only [Swift.Flow.inlet,Eye.names,flow,Pitch.alarm,incoming,program,header]
  cases (f j).2 <;> simp

theorem Running.consistent (h : Running p c s f) (l : Linked p c) :
    (flow p c s f).Consistent := ⟨rfl,delta p c s f,h.wrote l,h.report⟩

theorem Running.ordered (h : Running p c s f) : (flow p c s f).Ordered :=
  fun k => ⟨_,Runs.fifo h k⟩

def observe (f : Stream) (i : Nat) := alarm f (i/9) (i%9)

theorem Running.occurrence (h : Running p c s f) (n : Nat) :
    (∃i,9*n≤i ∧ observe f i=true) ↔ ∃j,n≤j ∧ (flow p c s f).report j=true := by
  constructor
  · rintro ⟨i,l,a⟩
    have b := a
    rw [observe,(Line.lamps h _ _ (by omega)).2,flag,Bool.and_eq_true,
      Bool.and_eq_true,Bool.and_eq_true,beq_iff_eq] at b
    rw [observe,b.1.1.1] at a
    exact ⟨i/9,by omega,a⟩
  rintro ⟨j,l,a⟩
  refine ⟨9*j,by omega,?_⟩
  rw [observe,show 9*j/9=j by omega,show 9*j%9=0 by omega]
  exact a

end Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Radix
