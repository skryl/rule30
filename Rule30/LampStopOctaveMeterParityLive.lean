import Rule30.LampStopOctaveMeterParity

/-!
The parity digit is a real control input at every event boundary.
A one-site change of that digit keeps the high part and starts the
entire remaining arithmetic from the newly encoded integer.
-/
namespace Rule30.LampStop.Octave.Meter.Parity
open HiddenFollow.Phase
open HiddenTile.Relay (put)
open Wander (Cmd Live space time value)
open Stream (Event Active jobs budget base port ending level)

def epoch (A B X g : Nat) (d : Bool) (u : List Event) :=
  base A B X+time d (Stream.compile g u)
def site (j : Int) (A B X g : Nat) (d : Bool) (u : List Event) :=
  j-↑(Stream.span g u)-675+↑(epoch A B X g d u)

variable {x : Row} {i : Int} {A B X g : Nat} {u v : List Event} {d : Bool}

theorem clock (A B X g : Nat) (d : Bool) (u : List Event) (c : X≤B) :
    (↑(epoch A B X g d u):Int)+3060*high (eval (pack X d) u)=
      ↑A+500+3060*↑B+↑(budget g u) := by
  have p := (Stream.steps g u d).2.1
  rw [epoch,base,(figures _ d u).2]
  omega

theorem part (h : Active x A B X d (u++v)) (e : g=Stream.size B (u++v)) :
    let j := port A B (u++v)
    let z := eval (pack X d) u
    Live (run x (epoch A B X g d u)) (site j A B X g d u-519) (bit z)
      (Stream.compile g v++ending g) := by
  obtain ⟨o,t,a,b,c⟩ := h.pulse
  have s : Stream.tape B (u++v)=Stream.compile g u++(Stream.compile g v++ending g) := by
    rw [Stream.tape,←e,(Stream.split g u v).1,List.append_assoc]
  obtain ⟨r,_,p⟩ := Stream.steps g u d
  have y := h.receiver.live a s (k:=epoch A B X g d u) (i:=site (port A B (u++v)) A B X g d u)
    (by rw [b,c];rfl) (by rw [r];rfl)
  rw [c,p,←(figures X d u).1] at y
  exact y

def Outcome (x : Row) (i : Int) (g : Nat) (z : Int) (v : List Event) (b : Bool) :=
  let y := eval (pack (high z) b) v
  let t := time b (Stream.compile g v)
  (↑t:Int)+3060*(high y-high z)=↑(budget g v) ∧
  run x t (i-↑(Stream.span g v)+↑t)=bit y

theorem follows (z : Int) (h : Live x (i-519) (bit z) (Stream.compile g v++ending g)) (b : Bool) :
    Outcome (put x i b) i g z v b := by
  have w := h.write b
  rw [Int.sub_add_cancel] at w
  have r := (w.go (u:=Stream.compile g v)).physical.1.raw
  obtain ⟨s,t,p⟩ := Stream.steps g v b
  rw [s,p,show ∀n:Nat,i-519-↑(Stream.span g v)+↑n+519=i-↑(Stream.span g v)+↑n by intro;omega] at r
  dsimp only [Outcome]
  rw [(figures _ b v).1,(figures _ b v).2]
  exact ⟨by omega,r⟩

theorem control (h : Active x A B X d (u++v)) :
    let g := Stream.size B (u++v)
    let i := site (port A B (u++v)) A B X g d u
    let t := epoch A B X g d u
    let z := eval (pack X d) u
    run x t i=bit z ∧ (↑t:Int)+3060*high z=↑A+500+3060*↑B+↑(budget g u) ∧
    ∀b,Outcome (put (run x t) i b) i g z v b := by
  have p := part (u:=u) (v:=v) h rfl
  have y := p.1.raw
  rw [Int.sub_add_cancel] at y
  exact ⟨y,clock _ _ _ _ _ _ h.limit,follows _ p⟩

theorem result (h : Active x A B X d u) :
    detector.eventually x ↔ 0<eval (pack X d) u := by
  rw [h.alarm,computed,positive]
  rfl

theorem tested (h : Active x A B X d (u++.check::v))
    (l : A≤4400+10489*(u++.check::v).length) :
    let z := eval (pack X d) u
    let f := eval (pack X d) (u++.check::v)
    let g := Stream.size B (u++.check::v)
    let t := Stream.date A B g X d u
    let i := Stream.station A B u v
    Path.Report x i t (decide (z≤0)) ∧
      ∀b,detector.eventually (put (run x t) i b) ↔ b=decide (z≤0) ∧ 0<f := by
  have p := h.compare (u:=u) (v:=v) l
  have e : decide (eval (pack X d) u≤0)=Gate.sign (level d X u) := by
    have a := positive (↑X+change d (jobs u)) (state d (jobs u))
    simp only [computed,Gate.sign,level,decide_eq_decide]
    omega
  dsimp only
  rw [e,computed,positive]
  exact ⟨p.1,fun b => (p.2.2 b).2⟩

end Rule30.LampStop.Octave.Meter.Parity
