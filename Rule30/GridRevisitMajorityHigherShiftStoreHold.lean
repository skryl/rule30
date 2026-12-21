import Rule30.GridRevisitMajorityHigherShiftStoreTransfer

/-!
Keep both operands for any requested number of complete periods
before executing a NAND. Six ticks into each period the two
actual bits are visible on separate sites. Changing the upper
one changes just that operand in the rest of the computation.
-/
namespace Rule30.Grid.Revisit.Majority.Higher.Shift.Store.Fan
open Diagonal (Tape)
open Diagonal.Packets (readAt)
open Word (Line)
set_option maxHeartbeats 2100000
set_option maxRecDepth 5000
set_option Elab.async false

def six := Register.pulses "000300"
def ten := Register.pulses "0300030003"
def exposed (g u : Bool) : Data := ⟨90,(feed (state g u) six).bits &&& mask⟩
def delay : Nat → Tape → Tape
  | 0,f => f
  | t+1,f => prepend six (prepend ten (delay t f))

structure Held (x : Row) (p : Int) (g u : Bool) (f : Tape) : Prop where
  data : Loaded x p (state g u)
  stock : readAt x (p-1)=f

structure Visible (x : Row) (p : Int) (g u : Bool) (f : Tape) : Prop where
  data : Loaded x p (exposed g u)
  stock : readAt x (p-1)=prepend ten f

theorem first : ∀g u : Bool,90≤(feed (state g u) six).width := by decide +kernel
theorem read : ∀g u : Bool,(exposed g u).bits.testBit 1=g ∧
    (exposed g u).bits.testBit 89=u := by decide +kernel
theorem last : ∀g u : Bool,90≤(feed (exposed g u) ten).width ∧
    ((feed (exposed g u) ten).bits &&& mask)=slice g u := by decide +kernel
theorem varying : ∀g u : Bool,((exposed g u).bits ^^^ (exposed g (!u)).bits)=(1 <<< 89) := by
  decide +kernel

variable {x : Row} {p : Int} {g u : Bool} {f : Tape} {t : Nat}

theorem reveal (h : Held x p g u (prepend six (prepend ten f))) :
    Visible (run x 6) (p-6) g u f := by
  have a : Supply x p six (prepend ten f) := h.stock
  have c := trim (evolve h.data a.first) (first g u) rfl
  have d := a.later
  rw [show six.length=6 by rfl,show (↑(6:Nat):Int)=6 by rfl] at c d
  exact ⟨c,d⟩

theorem Visible.values (h : Visible x p g u f) : x (p+1)=g ∧ x (p+89)=u := by
  have a := h.data 1 (by change 1<90;decide)
  have c := h.data 89 (by change 89<90;decide)
  rw [(read g u).1,Int.natCast_one] at a
  rw [(read g u).2,show (↑(89:Nat):Int)=89 by rfl] at c
  exact ⟨a,c⟩

theorem Visible.change (h : Visible x p g u f) : Visible (interrupt x p) p g (!u) f := by
  refine ⟨?_,(untouched _ _).trans h.stock⟩
  intro i l
  change i<90 at l
  by_cases e : i=89
  · subst i
    rw [interrupt,HiddenTile.Relay.put,show (↑(89:Nat):Int)=89 by rfl,
      if_pos rfl,h.values.2,(read g (!u)).2]
  have a := congrArg (fun r : Nat=>r.testBit i) (varying g u)
  simp only [Nat.testBit_xor,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow] at a
  simp [e,Ne.symm e] at a
  rw [interrupt,HiddenTile.Relay.put,if_neg (by omega),h.data _ l]
  exact a

theorem Visible.close (h : Visible x p g u f) : Held (run x 10) (p-10) g u f := by
  have a : Supply x p ten f := h.stock
  have c := trim (evolve h.data a.first) (last g u).1 (last g u).2
  have d := a.later
  rw [show ten.length=10 by rfl,show (↑(10:Nat):Int)=10 by rfl] at c d
  exact ⟨c,d⟩

theorem Held.wait (h : Held x p g u (delay t f)) :
    Held (run x (16*t)) (p-↑(16*t:Nat)) g u f := by
  induction t generalizing x p with
  | zero => simpa [delay,run] using h
  | succ t ih =>
    rw [delay] at h
    have d := ih (reveal h).close
    rw [←run_add,←run_add,show 6+(10+16*t)=16*(t+1) by omega,
      show p-6-10-↑(16*t:Nat)=p-↑(16*(t+1):Nat) by omega] at d
    exact d

theorem Held.fire (h : Held x p g u (delay t (load f))) :
    Line (run x (16*t+150)) (p-↑(16*t:Nat)-62) (false,!(g && u)) f := by
  rw [run_add]
  exact nand h.wait.data h.wait.stock

theorem Visible.fire (h : Visible x p g u (delay t (load f))) :
    Line (run x (160+16*t)) (p-72-↑(16*t:Nat)) (false,!(g && u)) f := by
  have a := h.close.fire
  rw [←run_add,show 10+(16*t+150)=160+16*t by omega,
    show p-10-↑(16*t:Nat)-62=p-72-↑(16*t:Nat) by omega] at a
  exact a

end Rule30.Grid.Revisit.Majority.Higher.Shift.Store.Fan
