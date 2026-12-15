import Rule30.DoublePortState
import Rule30.CompassPlane

/-!
A 28-cell program restored after every 64 ticks. Bit zero of the
word is the leftmost ray. The two low rays carry different parities
at different times. All finite tables are checked in the kernel.
-/
namespace Rule30.Double
open Rotor.Front.Pair.Compass.Four (sweep)

/-- Only these three residues are needed to run the physical port. -/
structure Port where
  a : Fin 16
  p : Bool
  q : Bool
  deriving DecidableEq, Repr

namespace Port

/-- The sixteen launch words for even B and even C. -/
private def even (a : Fin 16) : Nat :=
  match a.val with
  | 0 => 0x804e37c
  | 1 => 0x804ed71
  | 2 => 0x804e3e8
  | 3 => 0x804ed85
  | 4 => 0x804e345
  | 5 => 0x804ed51
  | 6 => 0x804e3d1
  | 7 => 0x804eda8
  | 8 => 0x804e378
  | 9 => 0x804ed75
  | 10 => 0x804e3ed
  | 11 => 0x804ed81
  | 12 => 0x804e340
  | 13 => 0x804ed54
  | 14 => 0x804e3d5
  | _ => 0x804edac

/-- On eight phases, changing B parity needs only a single cell. -/
def direct (a : Fin 16) := (0x22dd:Nat).testBit a.val

def code (u : Port) : Nat :=
  even u.a ^^^ (if u.p then (if direct u.a then 2 else 3) else 0) ^^^ u.q.toNat

def debit (u : Port) : Bool := u.p ^^ (0x64e5:Nat).testBit u.a.val

def next (u : Port) : Port :=
  ⟨State.down u.a, u.p ^^ decide (u.a≠0), u.q ^^ u.debit⟩

/-- Simultaneous launch decoder. -/
def readA (w : Nat) : Nat :=
  let a := w.testBit 10
  let b := w.testBit 7
  let c := w.testBit 5 ^^ w.testBit 6
  let d := !(w.testBit 2 ^^ a ^^ b ^^ (a && b && c))
  a.toNat + 2*b.toNat + 4*c.toNat + 8*d.toNat

theorem all (f : Port → Prop) (h : ∀ a p q, f ⟨a,p,q⟩) (u : Port) : f u := by
  cases u
  exact h ..

theorem lead (u : Port) : 2^27≤u.code ∧ u.code<2^28 := by
  revert u
  apply all
  decide +kernel

theorem read (u : Port) : readA u.code=u.a.val ∧ u.code.testBit 1=u.p := by
  revert u
  apply all
  decide +kernel

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1000000 in
theorem step (u : Port) : sweep 1 u.code 64=u.next.code := by
  revert u
  apply all
  decide +kernel

end Port

namespace State

def p (s : State) := decide (s.b%2=1)
def q (s : State) := decide (s.c%2=1)
def port (s : State) : Port := ⟨s.a,s.p,s.q⟩
def code (s : State) := s.port.code

theorem advance (s : State) : s.next.port=s.port.next := by
  have h : s.next.p=(s.p ^^ decide (s.a≠0)) := by
    by_cases a : s.a=0 <;> by_cases b : s.b%2=1 <;>
      simp [p,next,a,b] <;> omega
  have e : s.port.debit=spend s.a s.b := rfl
  have l : s.next.q=(s.q ^^ s.port.debit) := by
    rw [e]
    cases a : spend s.a s.b <;> by_cases c : s.c%2=1 <;>
      simp [q,next,a,c] <;> omega
  change Port.mk (down s.a) s.next.p s.next.q = _
  rw [h,l]
  rfl

theorem step (s : State) : sweep 1 s.code 64=s.next.code := by
  rw [code,code,advance,s.port.step]

theorem lead (s : State) : 2^27≤s.code ∧ s.code<2^28 := s.port.lead

theorem read (s : State) : Port.readA s.code=s.a.val ∧ s.code.testBit 1=s.p :=
  s.port.read

theorem a_of_code {s r : State} (h : s.code=r.code) : s.a=r.a := by
  apply Fin.ext
  rw [← s.read.1,h,r.read.1]

private theorem join (x m n : Nat) :
    sweep 1 x (m+n)=sweep 1 (sweep 1 x m) n := by
  induction m generalizing x with
  | zero => rw [Nat.zero_add,sweep]
  | succ m ih =>
    rw [Nat.succ_add]
    exact ih (Plan.Packed.update 1 x)

theorem steps (s : State) (n : Nat) :
    sweep 1 s.code (64*n)=(iterateSource next s n).code := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ,Nat.add_comm,join,step,ih,iterateSource]

theorem period (s : State) : sweep 1 s.code 2048=s.code := by
  rw [show 2048=64*32 by decide,steps,next32]
  have h : (s.b-30)%2=s.b%2 := by omega
  have e : (s.c-16)%2=s.c%2 := by omega
  simp only [code,port,p,q,h,e]

/- A period has 32 commands. Reduce the inverse check to the
last 48 ticks of one command after 30 whole commands. -/
set_option maxRecDepth 3000 in
set_option maxHeartbeats 5000000 in
private theorem quiet (u : Port) (d : Fin 28) :
    (sweep 1 u.code (48-d.val) >>> d.val)%512≠167 := by
  revert u
  apply Port.all
  revert d
  decide +kernel

theorem clean (s : State) (d : Fin 28) :
    (sweep 1 s.code (1968-d.val) >>> d.val)%512≠167 := by
  rw [show 1968-d.val=64*30+(48-d.val) by omega,join,steps]
  exact quiet _ d

end State
end Rule30.Double
