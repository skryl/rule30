import Rule30.PentaTollSwiftBootSoloBounceCycle

/-! Site 5 alone has a one-place physical FIFO. At each burst it
holds q, then NAND(q,r) and XOR(q,r) on the next two ticks. The
NAND itself returns at the next burst on the same site. This
works indefinitely and for arbitrary eastern data. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Bounce.Pulse
open Rule30.Two.Feedback Rule30.Two.Feedback.Control
open Rule30.Packet (Has evolve)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1600000

theorem arithmetic (q r : Bool) :
    (evolve (Key.burst.packed (q,r)) 1).testBit 23=(!(q && r)) ∧
    (evolve (Key.burst.packed (q,r)) 2).testBit 22=(q ^^ r) := by
  cases q <;> cases r <;> decide +kernel

theorem gate5 {x y : Row} {q r : Bool}
    (v : Five.Held x (Dense.load Key.burst.seq y) (Key.burst.addr (q,r))) :
    run x 1 5=(!(q && r)) ∧ run x 2 5=(q ^^ r) := by
  have a := Routing.Op.readied (y:=Dense.load [140453,140453,140453] y)
    (Dense.shielded Key.burst.codeSafe) v.base
  have e : Has x (-19) 19 Key.burst.code := a.1
  have g := e.append (m:=8) v.data
  have u := g.after (m:=25) 1 (by decide)
  have z := g.after (m:=23) 2 (by decide)
  exact ⟨(u 23 (by decide)).symm.trans (arithmetic q r).1,
    (z 22 (by decide)).symm.trans (arithmetic q r).2⟩

variable {x : Row}

theorem Active.gate (h : Active x) :
    run x 1 5=(!(x 5 && x 4)) ∧ run x 2 5=(x 5 ^^ x 4) := by
  obtain ⟨q,b,v⟩ := h
  have f : Five.Held x p.tape (EyeLatch.address q b) := v
  rw [(EyeLatch.read f).2.1,(EyeLatch.read f).1]
  have r : Five.Held x (Dense.load Key.burst.list
      (Key.burst.endTape p.destination (Rule30.Penta.Toll.gate (Eye.flight p.tape))))
      (Key.burst.addr (q,b)) := ⟨v.base.trans p.steady,v.data⟩
  rw [Key.list,Five.Device.tape_append] at r
  exact gate5 r

theorem Active.feedback (h : Active x) : run x 69537 5=run x 1 5 := by
  rw [h.advance.2,h.gate.1]
  cases x 5 <;> cases x 4 <;> rfl

def before (x : Row) (j : Nat) := run x (69537*j) 5
def after (x : Row) (j : Nat) := run x (69537*j+1) 5
def sumBit (x : Row) (j : Nat) := run x (69537*j+2) 5
def buffer (x : Row) : Nat → List Bool
  | 0 => [x 5]
  | j+1 => (buffer x j).tail++[after x j]

theorem Active.equations (h : Active x) (j : Nat) :
    before x (j+1)=after x j ∧ after x j=(!(before x j && run x (69537*j) 4)) ∧
      sumBit x j=(before x j ^^ run x (69537*j) 4) := by
  rw [before,after,before,sumBit,Nat.mul_succ,run_add,run_add,run_add]
  exact ⟨(h.always j).feedback,(h.always j).gate⟩

theorem Active.fifo (h : Active x) (j : Nat) : buffer x j=[before x j] := by
  induction j with
  | zero => rfl
  | succ j ih => rw [buffer,ih,(h.equations j).1];rfl

theorem Active.returned (h : Active x) (j : Nat) :
    let t := 69537*j+1
    run x (t+69536) 5=run x t 5 ∧ (buffer x (j+1)).head?=some (run x t 5) := by
  dsimp only
  rw [show 69537*j+1+69536=69537*(j+1) by omega,h.fifo,(h.equations j).1]
  exact ⟨(h.equations j).1,rfl⟩

theorem Active.decode (h : Active x) :
    run x 1 3=(x 5 ^^ run x 2 5) ∧ run x 3 4=(x 5 && run x 2 5) ∧
      run x 3 3=(!x 5 && run x 2 5) := by
  rw [h.lamps.1,h.lamps.2.1,h.lamps.2.2,h.gate.2]
  cases x 4 <;> cases x 5 <;> decide

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Bounce.Pulse
