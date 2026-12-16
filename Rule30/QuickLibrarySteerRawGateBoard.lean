import Rule30.QuickLibrarySteerRawGateJoin

namespace Rule30.Quick.Seven.Library.Steer.RawGate
open Packet Plan.Packed
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 2048
set_option maxRecDepth 9000
open Rule30.Rotor.Front.Pair.Compass.Queue.Flare (bit)
open Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Pin (Port Fits place)
open Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Pin.Passage (Verdict)
open Rule30.Rotor.Front.Pair.Compass.Queue
open Rule30.DoubleRelay.Bobbin.Track.Quiet.Dock (west)

/-! Each pending instruction occupies a ten-cell slot followed
by the live register at j. All cells east of j remain free. -/

structure Cmd where
  op : Op
  d : Bool
  deriving DecidableEq, Repr

def Cmd.run (c : Cmd) (s : Bool) := gate c.op s c.d
def eval : List Cmd → Bool → Bool
  | [],s => s
  | c::v,s => eval v (c.run s)

def layout (j : Int) : List Cmd → Row
  | [] => Flare.Pin.template j
  | c::v => fun i => if i<j-10 then west 6 (pair c.op) (j-5) (layout (j-4) v) i
    else (block c.op c.d).testBit (i-(j-10)).toNat

structure Board (x : Row) (j : Int) (v : List Cmd) (s : Bool) : Prop where
  lower : ∀i<j,x i=layout j v i
  bit : x j=s

variable {x : Row} {j : Int} {v : List Cmd} {s : Bool} {c : Cmd}

theorem instruction (j i : Int) (c : Cmd) (v : List Cmd) :
    layout j (c::v) i=if i<j-10 then west 6 (pair c.op) (j-5) (layout (j-4) v) i
      else (block c.op c.d).testBit (i-(j-10)).toNat := rfl

theorem Board.frame (h : Board x j (c::v) s) :
    Has x (j-10) 11 (stripe c.op s c.d) := by
  intro k u
  obtain ⟨p,b,_⟩ := data c.op s c.d
  by_cases e : k<10
  · rw [h.lower _ (by omega),instruction,if_neg (by omega),p ⟨k,e⟩,
      show (j-10+↑k-(j-10)).toNat=k by omega]
  rw [show k=10 by omega,b,show j-10+↑(10:Nat)=j by omega,h.bit]

theorem Board.input (h : Board x j (c::v) s) : x (j-2)=c.d := by
  have e := h.frame 8 (by decide)
  rw [show j-10+↑(8:Nat)=j-2 by omega,(data c.op s c.d).2.2.1] at e
  exact e.symm

theorem Board.next (h : Board x j (c::v) s) :
    Board (run x 6) (j-4) v (c.run s) := by
  have f := applyGate (y:=layout (j-4) v) h.frame (by
    intro i l
    rw [h.lower i (by omega),instruction,if_pos l])
  exact ⟨f.1,f.2⟩

theorem Board.after (w : List Cmd) (h : Board x j (w++v) s) :
    Board (run x (6*w.length)) (j-4*↑w.length) v (eval w s) := by
  induction w generalizing x j s with
  | nil => simpa [eval,run] using h
  | cons c w ih =>
    have k := ih h.next
    rw [List.length_cons,eval,show 6*(w.length+1)=6+6*w.length by omega,run_add,
      show j-4*↑(w.length+1:Nat)=j-4-4*↑w.length by omega]
    exact k

theorem Board.output (h : Board x j v s) :
    let a := j-4*↑v.length
    Port (run x (6*v.length)) a ∧ run x (6*v.length) a=eval v s := by
  have e := Board.after (v:=[]) v (by rw [List.append_nil];exact h)
  dsimp only
  refine ⟨⟨?_,?_⟩,e.bit⟩
  · intro i l
    rw [e.lower _ (by omega),layout,Flare.Pin.template,if_pos l]
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases l : i<9
  · rw [Center.word_bit _ _ l,e.lower _ (by omega),layout,Flare.Pin.template,
      if_neg (by omega),show (j-4*↑v.length-9+↑i-(j-4*↑v.length-9)).toNat=i by omega]
  have r := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_gt l)
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Center.Reverse.short ..) r),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 246<2^9) r)]

end Rule30.Quick.Seven.Library.Steer.RawGate
