import Rule30.DoubleTapeThreeTandem
import Rule30.DoubleTapeThreeReportSignal

/-!
A fixed stationary station for arbitrarily many limbs. One or two
debits start on the low limb. All three possible residual borrow
pairs have their own trit, so both writes extend across the full
word. Reporting is independently scheduled.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Tandem
open Two.Feedback
open Five.PairLatch (value terminal exact_borrow)
open Five.Tandem (subtract terminal_append subtract_append zero_first)
set_option Elab.async false

structure Bank where
  bits : Nat → List Bool
  width : ∀ i, 0<(bits i).length ∧ (bits i).length≤8

namespace Bank

def lower (w : Bank) : Nat → List Bool
  | 0 => []
  | i+1 => w.lower i++w.bits i

def initialB (q : State) := decide (q=2)
def initialC (q : State) := decide (q≠1)
def residual (b c : Bool) : State := if b then 1 else if c then 0 else 2
def B (w : Bank) (q : State) (i : Nat) := terminal (w.lower i) (initialB q)
def C (w : Bank) (q : State) (i : Nat) := terminal (subtract (w.lower i) (initialB q)) (initialC q)
def block (w : Bank) (i : Nat) : Tandem :=
  ⟨w.bits i, if i=0 then initialB else fun s => decide (s=1),
    if i=0 then initialC else fun s => decide (s=0), residual⟩
def script (w : Bank) : Cycle.Stream := fun i => (w.block i).op
def state (w : Bank) (q : State) (i : Nat) := Cycle.state w.script q i
def input (w : Bank) (r : Report.Flags) (q : State) := Report.input 6 w.script r q
def row (x : Row) (i : Nat) := run x (14646*i+8888)

theorem nonempty (w : Bank) (i : Nat) : 0<(w.lower (i+1)).length := by
  rw [lower,List.length_append]
  have := w.width i
  omega

theorem flags (w : Bank) (q : State) (i : Nat) :
    w.B q (i+1)=(initialB q && decide (value (w.lower (i+1))=0)) ∧
    w.C q (i+1)=(initialC q && decide (value (w.lower (i+1))=(initialB q).toNat)) := by
  rw [B,C,exact_borrow,exact_borrow]
  simp [zero_first _ (initialB q) (w.nonempty i)]

theorem distinct (w : Bank) (q : State) (i : Nat) :
    ¬(w.B q (i+1)=true ∧ w.C q (i+1)=true) := by
  rw [(w.flags q i).1,(w.flags q i).2]
  cases initialB q <;> simp <;> omega

private theorem transfer (w : Bank) (q : State) (i : Nat)
    (h : (w.block i).first (w.state q i)=w.B q i ∧ (w.block i).second (w.state q i)=w.C q i) :
    w.state q (i+1)=residual (w.B q (i+1)) (w.C q (i+1)) := by
  change (w.block i).op.next (w.state q i)=_
  rw [loop_next,next,left,right,intermediate,h.1,h.2]
  simp only [B,C,lower,subtract_append,terminal_append]
  rfl

theorem entry (w : Bank) (q : State) (i : Nat) :
    (w.block i).first (w.state q i)=w.B q i ∧ (w.block i).second (w.state q i)=w.C q i := by
  induction i with
  | zero => exact ⟨rfl,rfl⟩
  | succ i ih =>
    rw [w.transfer q i ih]
    have e : ∀ b c, ¬(b=true ∧ c=true) →
        decide (residual b c=1)=b ∧ decide (residual b c=0)=c := by decide +kernel
    exact e _ _ (w.distinct q i)

theorem control (w : Bank) (q : State) (i : Nat) :
    w.state q (i+1)=residual (w.B q (i+1)) (w.C q (i+1)) :=
  w.transfer q i (w.entry q i)

theorem cost (w : Bank) (i : Nat) : (w.script i).period=5758 := by
  rw [script,duration,show (w.block i).bits=w.bits i by rfl]
  have := w.width i
  omega

theorem fits (w : Bank) : Report.fits 6 w.script := by
  intro i
  rw [w.cost]
  decide

theorem clock (w : Bank) (i : Nat) : Report.clock 6 w.script i=14646*i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Report.clock,Report.period,w.cost,ih,show Report.wait 6=8888 by rfl]
    omega

variable {x : Row} {q : State} {r : Report.Flags} {w : Bank}

theorem trace (a : Report.Site 6 w.script r 0 x q) (i : Nat) :
    (w.block i).Trace (row x i) (w.state q i) := by
  have h := a.execute i
  rw [w.clock] at h
  have e := h.leave.prepared
  rw [Report.payload] at e
  rw [row,Rule30.run_add]
  exact (Tandem.send e h.leave.2).1

def samples (w : Bank) (x : Row) (f : Row → Nat → List Bool) : Nat → List Bool
  | 0 => []
  | i+1 => w.samples x f i++f (Borrow.start (row x i)) (w.bits i).length

def operand (w : Bank) (x : Row) := w.samples x Five.Tandem.opened
def middle (w : Bank) (x : Row) := w.samples x Five.Tandem.firstWord
def output (w : Bank) (x : Row) := w.samples x Five.Tandem.secondWord

theorem sampled (i : Nat)
    (a : ∀ j, j<i → (w.block j).Trace (row x j) (w.state q j)) :
    w.operand x i=w.lower i ∧
    w.middle x i=subtract (w.lower i) (initialB q) ∧
    w.output x i=subtract (w.middle x i) (initialC q) := by
  induction i with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ i ih =>
    have h := a i (by omega)
    have ih := ih (fun j lt => a j (by omega))
    have e := h.first
    have g := h.second
    rw [intermediate,(w.entry q i).1] at e
    rw [(w.entry q i).2] at g
    change w.operand x i++(w.block i).input (row x i)=w.lower (i+1) ∧
      w.middle x i++(w.block i).middle (row x i)=subtract (w.lower (i+1)) (initialB q) ∧
      w.output x i++(w.block i).output (row x i)=
        subtract (w.middle x i++(w.block i).middle (row x i)) (initialC q)
    rw [h.opened,g,e,ih.1,ih.2.2,ih.2.1,lower,subtract_append,
      subtract_append (subtract (w.lower i) (initialB q))]
    exact ⟨rfl,rfl,rfl⟩

theorem words (a : Report.Site 6 w.script r 0 x q) (i : Nat) :
    w.operand x i=w.lower i ∧
    w.middle x i=subtract (w.lower i) (initialB q) ∧
    w.output x i=subtract (w.middle x i) (initialC q) :=
  sampled i (fun j _ => trace a j)

theorem measured (i : Nat)
    (a : ∀ j, j<i → (w.block j).Trace (row x j) (w.state q j)) :
    value (w.middle x i)+(initialB q).toNat=
      value (w.operand x i)+2^(w.lower i).length*(w.B q i).toNat ∧
    value (w.output x i)+(initialC q).toNat=
      value (w.middle x i)+2^(w.lower i).length*(w.C q i).toNat := by
  obtain ⟨u,b,c⟩ := sampled i a
  rw [c,b,u]
  have k := Five.Tandem.balance (subtract (w.lower i) (initialB q)) (initialC q)
  rw [Five.Tandem.length] at k
  exact ⟨Five.Tandem.balance _ _,k⟩

theorem equations (a : Report.Site 6 w.script r 0 x q) (i : Nat) :
    value (w.middle x i)+(initialB q).toNat=
      value (w.operand x i)+2^(w.lower i).length*(w.B q i).toNat ∧
    value (w.output x i)+(initialC q).toNat=
      value (w.middle x i)+2^(w.lower i).length*(w.C q i).toNat :=
  measured i (fun j _ => trace a j)

end Bank
end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Tandem
