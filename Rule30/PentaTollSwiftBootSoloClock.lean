import Rule30.PentaTollSwiftBootSoloFIFO

/-! A one-tick choice between a raw bit and its inverse at each
of two fixed sites. The input register is site 4. Exactly nine
ticks later site −3 has the same value. No inversion or change
of site is needed in the observer. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo
open Rule30.Two.Feedback Rule30.Two.Feedback.Control
open Rule30.Packet (Has evolve)
open Attach (East)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1200000

theorem pulseBits (b : Bool) :
    (evolve (Key.burst.packed (false,b)) 9).testBit 7=b ∧
    (evolve (Key.burst.packed (false,b)) 10).testBit 6=(!b) := by
  cases b <;> decide +kernel

theorem westernBits {x y : Row} {b : Bool}
    (e : Five.Held x (Dense.load Key.burst.seq y) (Key.burst.addr (false,b))) :
    run x 9 (-3)=b ∧ run x 10 (-3)=(!b) := by
  have a := Routing.Op.readied (y:=Dense.load [140453,140453,140453] y)
    (Dense.shielded Key.burst.codeSafe) e.base
  have v : Has x (-19) 19 Key.burst.code := a.1
  have c := v.append (m:=8) e.data
  have u := c.after (m:=8) 9 (by decide)
  have r := c.after (m:=7) 10 (by decide)
  exact ⟨(u 7 (by decide)).symm.trans (pulseBits b).1,(r 6 (by decide)).symm.trans (pulseBits b).2⟩

theorem centralBits {x y : Row} {b : Bool}
    (e : Five.Held x y (Eye.state false b)) : x 4=b ∧ run x 1 4=(!b) := by
  obtain ⟨g,h,_⟩ := EyeLatch.read (q:=false) (b:=b) e
  have t : x 3=true := (e.data 3 (by decide)).symm.trans
    (show (Five.packet (Eye.state false b)).testBit 3=true by cases b <;> decide)
  refine ⟨g,?_⟩
  change localRule (x 3) (x 4) (x 5)=_
  rw [t,g,h]
  cases b <;> rfl

theorem Profile.dual (p : Profile) (u : East) :
    let x := Attach.board p.tape false u
    run x 344 4=u 0 ∧ run x 345 4=(!u 0) ∧
      run x 353 (-3)=u 0 ∧ run x 354 (-3)=(!u 0) := by
  let x := Attach.board p.tape false u
  have r := warm p.tape false u
  have v : Five.Held (run x 344) (Dense.load Key.burst.list
      (Key.burst.endTape p.destination (gate (Eye.flight p.tape)))) (Key.burst.addr (false,u 0)) :=
    ⟨r.base.trans p.steady,r.data⟩
  rw [Key.list,Five.Device.tape_append] at v
  have a := westernBits (b:=u 0) v
  have b := centralBits (b:=u 0) r
  rw [←run_add,←run_add] at a
  rw [←run_add] at b
  exact ⟨b.1,b.2,a⟩

theorem dual (u : East) :
    let x := Attach.board standard.tape false u
    run x 344 4=u 0 ∧ run x 345 4=(!u 0) ∧
      run x 353 (-3)=u 0 ∧ run x 354 (-3)=(!u 0) := standard.dual u

theorem Profile.pulses (p : Profile) (a : Bool) (w : List Bool) (j : Nat) :
    let x := p.raw a w
    let b := seen x j
    run x (69537*j+344) 4=b ∧ run x (69537*j+345) 4=(!b) ∧
    run x (69537*j+353) (-3)=b ∧ run x (69537*j+354) (-3)=(!b) := by
  dsimp only
  rw [p.eastern,Profile.raw,p.installed,run_add _ (69537*j) 344,
    run_add _ (69537*j) 345,run_add _ (69537*j) 353,run_add _ (69537*j) 354,p.closed.orbit]
  exact p.dual _

def late (j : Nat) := decide (j%4=3)
def readTime (j : Nat) := 69537*j + if late j then 345 else 344
def lampTime (j : Nat) := 69537*j + if late j then 354 else 353
def contact (x : Row) (j : Nat) := run x (readTime j) 4
def lamp (x : Row) (j : Nat) := run x (lampTime j) (-3)

theorem timed (j : Nat) :
    readTime j+9=lampTime j ∧ lampTime j<readTime (j+1) := by
  unfold readTime lampTime
  repeat' first | split | omega

theorem phases (j : Nat) :
    readTime (j+4)=readTime j+278148 ∧ lampTime (j+4)=lampTime j+278148 := by
  unfold readTime lampTime late
  rw [show (j+4)%4=j%4 by omega]
  omega

theorem actual (a : Bool) (w : List Bool) (j : Nat) :
    let x := raw a w
    let b := if late j then !(seen x j) else seen x j
    contact x j=b ∧ lamp x j=b := by
  let u := Attach.iterate standard.tape 69537 (Attach.input a w) j
  obtain ⟨g,h,r,s⟩ := dual u
  dsimp only
  rw [contact,lamp,readTime,lampTime,standard.eastern,raw,Profile.raw,standard.installed,
    run_add _ (69537*j) _,run_add _ (69537*j) _,standard.closed.orbit]
  split
  · exact ⟨h,s⟩
  exact ⟨g,r⟩

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo
