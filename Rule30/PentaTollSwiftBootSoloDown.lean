import Rule30.PentaTollSwiftBootSoloPhase

/-! A preceding high enables transmission of an incoming high.
Every low transmits a delimiter. The timing of a high at a single
site distinguishes these two symbols. Two successive low inputs
produce a separate raw zero-test contact. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Down
open Rule30.Two.Feedback Rule30.Two.Feedback.Control
open Rule30.Packet (Has evolve)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1500000

def control : Phase := ⟨fun _ b=>b⟩
def q (x : Row) (j : Nat) := control.phase x j
def low (x : Row) (j : Nat) := run x (69537*j+344) 2
def high (x : Row) (j : Nat) := run x (69537*j+345) 2
def zero (x : Row) (j : Nat) := run x (69537*j+348) 3
def Live (x : Row) :=
  ∀j,low x j=(!(seen x j)) ∧ high x j=(q x j && seen x j) ∧
    zero x j=(!(q x j) && !(seen x j))

theorem initial (x : Row) : q x 0=false := rfl
theorem next (x : Row) (j : Nat) : q x (j+1)=seen x j := rfl

theorem bits (a b : Bool) :
    (Key.burst.packed (a,b)).testBit 21=(!b) ∧
    (evolve (Key.burst.packed (a,b)) 1).testBit 20=(a && b) ∧
    (evolve (Key.burst.packed (a,b)) 4).testBit 18=(!a && !b) := by
  cases a <;> cases b <;> decide +kernel

theorem meter {x y : Row} {a b : Bool}
    (v : Five.Held x (Dense.load Key.burst.seq y) (Key.burst.addr (a,b))) :
    x 2=(!b) ∧ run x 1 2=(a && b) ∧ run x 4 3=(!a && !b) := by
  have r := Routing.Op.readied (y:=Dense.load [140453,140453,140453] y)
    (Dense.shielded Key.burst.codeSafe) v.base
  have t : Has x (-19) 19 Key.burst.code := r.1
  have s := t.append (m:=8) v.data
  have h := s.after (m:=25) 1 (by decide)
  have g := s.after (m:=19) 4 (by decide)
  exact ⟨(s 21 (by decide)).symm.trans (bits a b).1,
    (h 20 (by decide)).symm.trans (bits a b).2.1,(g 18 (by decide)).symm.trans (bits a b).2.2⟩

theorem live (a : Bool) (w : List Bool) : Live (control.raw a w) := by
  intro j
  let x := control.raw a w
  have r : Five.Held (run x (69537*j+344)) (Dense.load Key.burst.list
      (Key.burst.endTape control.destination (gate (Eye.flight control.tape))))
      (Key.burst.addr (q x j,seen x j)) := control.packet a w j
  rw [Key.list,Five.Device.tape_append] at r
  have f := meter (a:=q x j) (b:=seen x j) r
  rw [←run_add,←run_add] at f
  exact f

def send (x : Row) (j : Nat) :=
  (if low x j then [false] else [])++(if high x j then [true] else [])

theorem Live.send_eq {x : Row} (h : Live x) (j : Nat) :
    send x j=if seen x j then (if q x j then [true] else []) else [false] := by
  rw [send,(h j).1,(h j).2.1]
  cases seen x j <;> cases q x j <;> rfl

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Down
