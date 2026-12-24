import Rule30.BobbinLogicTailPrimeEpochSwitchRelay

/-!
For every width, an arithmetic operation writes the new parity
directly into a later gate. The lower operand and delay are fixed
for every high input. Both outcomes and old targets are independent,
even after prescribing a finite word of higher raw cells.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
namespace Field.Pair.Prime.Epoch.Half.Memory.Switch.Register.Split
open Arithmetic (Agree)
open Ruler.Tapped.Flow (Digital)
open Transit

set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000

variable {m x y : Nat} {f : Signals}
variable {s : Tape} {R : Nat → Nat} {d i : Nat}
variable {p : Chain.Signs} {u : Nat → Bool}

theorem setting_add (f : Signals) (m x : Nat) (hy : 0<y) (j : Nat) :
    setting f m x (y+j)=setting f m x y+2^m*j := by
  have b : (bias f m x).toNat≤y := by cases bias f m x <;> simp <;> omega
  rw [setting,setting,show y+j-(bias f m x).toNat=y-(bias f m x).toNat+j by omega,
    Nat.mul_add,Nat.add_assoc]

/-- At fixed phase, count strictly positive inputs starting at one.
    The gate reads a digital word as the high operand varies. -/
def probes (f : Signals) (m x wait : Nat) : Signals :=
  fun k j => f (setting f m x (k+1)+wait) (m+j)

theorem probe_digits (a : Digital f) (m x wait : Nat) :
    Digital (probes f m x wait) := by
  intro j k
  rw [probes,probes,Nat.add_right_comm k,setting_add f m x (by omega),
    Nat.add_right_comm _ _ wait,←Nat.pow_add,a]

def stream (s : Tape) (R : Nat → Nat) (i : Nat) (p : Chain.Signs) (c : Pair)
    (m x y : Nat) :=
  rows (compile s R i p c m x y) R i (delayToCarry s R i p c)

def Free (s : Tape) (R : Nat → Nat) (i : Nat) (p : Chain.Signs) (m x wait : Nat) :=
  ∀width (w : Tape),∃k<2^width,∀high c,
    let y := k+2^width*high+1
    let trace := stream s R i p c m x y
    Agree width (fun j => trace wait (m+j)) w

theorem free (h : Tower s d R) (a : Device s R i u p)
    (hx : x<2^m) (wait : Nat) : Free s R i p m x wait := by
  intro width w
  obtain ⟨k,b,e⟩ := Lag.assign
    (probe_digits (physical_digits h i p) m x wait) width w
  refine ⟨k,b,fun high c => ?_⟩
  dsimp only [stream]
  rw [rows_eq h a c hx (Nat.succ_pos _)]
  exact e high

def Sends (s : Tape) (R : Nat → Nat) (i : Nat) (p : Chain.Signs) (m : Nat) :=
  let f := physical s R i p
  ∃x<2^m,∃wait,0<wait ∧ wait≤2^m ∧ ∃sign,
    instruction f m x≠.hold ∧ Free s R i p m x wait ∧
    ∀c y,0<y →
      let trace := stream s R i p c m x y
      let result := (instruction f m x).act y
      Forwarded trace m wait sign ∧
      trace 1 m=(result.testBit 0 ^^ f 0 m) ∧
      (trace wait (m+1) ^^ trace (wait+1) (m+1))=(result.testBit 0 ^^ (f 0 m ^^ sign))

theorem sends (h : Tower s d R) (a : Device s R i u p) (m : Nat) :
    Sends s R i p m := by
  let f := physical s R i p
  have p' := physical_digits h i p
  obtain ⟨x,l,wait,b,r,sign,g⟩ := relay p' m
  have e (c : Pair) (y : Nat) (hy : 0<y) :
      Forwarded (stream s R i p c m x y) m wait sign := by
    have eq : stream s R i p c m x y=(fun t => f (setting f m x y+t)) :=
      funext (rows_eq h a c l hy)
    rw [eq]
    exact g y
  refine ⟨x,l,wait,b,r,sign,?_,free h a l wait,fun c y hy => ?_⟩
  · have q := (behavior h a (false,false) l (by decide : 0<1) 0).2.2.2.1
    have z := (e (false,false) 1 (by decide)).1
    change (_ ^^ _)=(instruction f m x).changes at q
    intro v
    rw [v] at q
    exact z ((show ∀a b : Bool,(a ^^ b)=Op.hold.changes → a=b by decide) _ _ q)
  have q := (behavior h a c l hy 1).2.2.1
  let trace := stream s R i p c m x y
  have v : trace 1 m=(((instruction f m x).act y).testBit 0 ^^ f 0 m) :=
    (show ∀a b c : Bool,a=(b ^^ c) → b=(a ^^ c) by decide) _ _ _ q
  refine ⟨e c y hy,v,?_⟩
  exact (e c y hy).2.2.trans ((congrArg (fun z => z ^^ sign) v).trans
    (Bool.xor_assoc _ _ _))

theorem coupled :
    ∃d R g,Tower (input false empty) d R ∧ Connected (input false empty) R g ∧
      ∀i m,
        let s := input false empty
        let f := physical s R i (g i)
        Independent s d R i (g i) m ∧ Selector logical f m ∧ Selector f f m ∧
        Sends s R i (g i) m := by
  obtain ⟨d,R,g,h,c,e⟩ := arithmetic
  exact ⟨d,R,g,h,c,fun i m =>
    ⟨(e i m).1,(e i m).2.1,(e i m).2.2,sends h (c i).1 m⟩⟩

end Field.Pair.Prime.Epoch.Half.Memory.Switch.Register.Split
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
