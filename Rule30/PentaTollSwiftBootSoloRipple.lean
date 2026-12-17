import Rule30.PentaTollSwiftBootSoloBounceCell

/-! A self-delimiting binary increment on the reflected receiver.
Each pair of raw packets is a digit and a continuation flag. The
last flag resets carry to one. At overflow the flag turn emits
110, which appends a new most significant digit. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Bounce.Pulse.Ripple
open Rule30.Two.Feedback Rule30.Two.Feedback.Control
open Rule30.Packet (Has evolve)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1800000

def code : List Bool → List Bool
  | [] => []
  | b::bs => b::(!bs.isEmpty)::code bs

def add (q : Bool) : List Bool → List Bool
  | [] => if q then [true] else []
  | b::bs => (q ^^ b)::add (q && b) bs

def value : List Bool → Nat
  | [] => 0
  | b::bs => b.toNat+2*value bs

theorem size (w : List Bool) : (code w).length=2*w.length := by
  induction w with
  | nil => rfl
  | cons b bs ih => rw [code,List.length_cons,List.length_cons,List.length_cons,ih];omega

theorem correct (q : Bool) (w : List Bool) : value (add q w)=value w+q.toNat := by
  induction w generalizing q with
  | nil => cases q <;> rfl
  | cons b bs ih =>
    rw [add,value,value,ih]
    cases b <;> cases q <;> simp <;> omega

theorem stays (q : Bool) {w : List Bool} (e : w≠[]) : add q w≠[] := by
  cases w with
  | nil => contradiction
  | cons b bs => rw [add];simp

theorem bits (q r : Bool) :
    (evolve (Key.burst.packed (q,r)) 1).testBit 20=(q && r) ∧
    (evolve (Key.burst.packed (q,r)) 2).testBit 20=(!q) ∧
    (evolve (Key.burst.packed (q,r)) 4).testBit 18=(!q && !r) ∧
    (evolve (Key.burst.packed (q,r)) 6).testBit 13=(!r) := by
  cases q <;> cases r <;> decide +kernel

theorem flagContacts {x y : Row} {q r : Bool}
    (v : Five.Held x (Dense.load Key.burst.seq y) (Key.burst.addr (q,r))) :
    run x 1 2=(q && r) ∧ run x 2 3=(!q) ∧ run x 4 3=(!q && !r) ∧ run x 6 0=(!r) := by
  have a := Routing.Op.readied (y:=Dense.load [140453,140453,140453] y)
    (Dense.shielded Key.burst.codeSafe) v.base
  have e : Has x (-19) 19 Key.burst.code := a.1
  have g := e.append (m:=8) v.data
  have u := g.after (m:=25) 1 (by decide)
  have z := g.after (m:=23) 2 (by decide)
  have f := g.after (m:=19) 4 (by decide)
  have j := g.after (m:=15) 6 (by decide)
  exact ⟨(u 20 (by decide)).symm.trans (bits q r).1,
    (z 20 (by decide)).symm.trans (bits q r).2.1,
    (f 18 (by decide)).symm.trans (bits q r).2.2.1,
    (j 13 (by decide)).symm.trans (bits q r).2.2.2⟩

def markers (x : Row) :=
  (if run x 1 2 then [true] else []) ++ (if run x 2 3 then [true] else []) ++
    (if run x 4 3 then [true] else []) ++ (if run x 6 0 then [false] else [])

def flag (x : Row) := run x 69537 4
def overflow (x : Row) := run (run x 69537) 4 3
def emit (x : Row) := run x 2 5::markers (run x 69537)
def next (x : Row) := run x 139074

variable {x : Row}

theorem taps (h : Active x) :
    run x 1 2=(x 5 && x 4) ∧ run x 2 3=(!x 5) ∧
      run x 4 3=(!x 5 && !x 4) ∧ run x 6 0=(!x 4) := by
  obtain ⟨q,b,v⟩ := h
  have f : Five.Held x p.tape (EyeLatch.address q b) := v
  rw [(EyeLatch.read f).2.1,(EyeLatch.read f).1]
  have r : Five.Held x (Dense.load Key.burst.list
      (Key.burst.endTape p.destination (Rule30.Penta.Toll.gate (Eye.flight p.tape))))
      (Key.burst.addr (q,b)) := ⟨v.base.trans p.steady,v.data⟩
  rw [Key.list,Five.Device.tape_append] at r
  exact flagContacts r

theorem status (h : Active x) :
    Active (next x) ∧ next x 5=(if flag x then x 5 && x 4 else true) ∧
      overflow x=(x 5 && x 4 && !flag x) := by
  obtain ⟨g,r⟩ := h.advance.1.advance
  rw [←run_add,show 69537+69537=139074 by decide] at g r
  refine ⟨g,?_,?_⟩
  · rw [next,r,h.feedback,h.gate.1,Bool.not_not,flag]
    cases run x 69537 4 <;> simp
  rw [overflow,(taps h.advance.1).2.2.1,h.feedback,h.gate.1,Bool.not_not,flag]

theorem output (h : Active x) :
    emit x=(x 5 ^^ x 4)::(if flag x then [true] else
      if x 5 && x 4 then [true,true,false] else [false]) := by
  obtain ⟨a,b,c,d⟩ := taps h.advance.1
  rw [emit,h.gate.2,markers,a,b,c,d,h.feedback,h.gate.1,flag]
  cases x 5 <;> cases x 4 <;> cases run x 69537 4 <;> rfl

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Bounce.Pulse.Ripple
