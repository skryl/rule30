import Rule30.TransitWakePulse

/-!
A sequence of three-input gates. At stage n the control, operand
and target occupy consecutive left-edge digits 2n, 2n+1 and 2n+2.
The first two are sampled at launch. The remaining word is sampled
when the rightward ray from the control meets the target's input.
The delays do not depend on the launch number.
-/
namespace Rule30.Transit.Sweep
open Wake (tap book raw cost pulse)
open Carrier (ray)
open Ruler.Tapped.Flow (Bits Digital)

structure Device where
  row : Row
  a : Int
  live : Center.Edge row a
  settle : Nat → Nat
  mono : ∀ {i j : Nat}, i≤j → settle i≤settle j
  safe : ∀ i, Wake.Rail (ray row (settle i)) (2^i) (tap row a i)

/-- A finite search bound works for every left edge. Shorter lock
times certified on the same row can also be used for scheduling. -/
def fromEdge {x : Row} {a : Int} (e : Center.Edge x a) : Device :=
  ⟨x,a,e,fun i => cost (2^i),Wake.cost.mono,Wake.ready e⟩

theorem Device.stable (d : Device) {i t : Nat} (le : d.settle i≤t) :
    Wake.Rail (ray d.row t) (2^i) (tap d.row d.a i) := by
  have r := (d.safe i).later (t-d.settle i)
  rwa [← Carrier.add,Nat.add_sub_cancel' le] at r

theorem Device.actual (d : Device) {i t : Nat} (le : d.settle i≤t) :
    book d.row d.a t i=raw d.row d.a t i := by
  have g := (d.stable le).double.multiple (Wake.bound (2^i)+1)
  rw [Nat.mul_right_comm,Nat.mul_comm _ 2] at g
  rw [book,Nat.add_comm,Carrier.add]
  exact g _ (Int.le_refl _)

def level (n : Nat) := 2*n
def period (n : Nat) := 2^level n
def address (d : Device) (n : Nat) := tap d.row d.a (level n)
def flight (d : Device) (n : Nat) :=
  (address d (n+1)-address d n-2).toNat/2
def launch (n b q : Nat) := b+period n*q
def delay (d : Device) (n j : Nat) := if j<2 then 0 else flight d n

def line (d : Device) (n b : Nat) : Bits :=
  fun q j => book d.row d.a (launch n b q+delay d n j) (level n+j)

def hit (d : Device) (n b q : Nat) :=
  book d.row d.a (launch n b q+flight d n+1) (level (n+1))

def change (d : Device) (n b q : Nat) := line d n b q 2 ^^ hit d n b q

variable (d : Device) (n b q : Nat)

theorem level.next : level (n+1)=level n+2 := by unfold level;omega
theorem period.pos : 0<period n := Nat.two_pow_pos _
theorem period.next : period (n+1)=period n*4 := by
  rw [period,period,level.next,Nat.pow_add]

theorem flight.exact :
    address d n+2*flight d n=address d (n+1)-2 ∨
      address d n+2*flight d n=address d (n+1)-3 := by
  have u := Wake.tap.next d.live (level n)
  have v := Wake.tap.next d.live (level n+1)
  rw [show level n+1+1=level n+2 by omega] at v
  unfold flight address
  rw [level.next]
  omega

theorem launch.add (k : Nat) : launch n b (q+k)=launch n b q+period n*k := by
  rw [launch,launch,Nat.mul_add,Nat.add_assoc]

theorem line.digital : Digital (line d n b) := by
  intro j k
  rw [line,line,launch.add,period,← Nat.pow_add,Nat.add_right_comm]
  exact Wake.digital d.live _ _

theorem line.stable (j : Nat) (lo : j<2) :
    line d n b (q+4) j=line d n b q j := by
  have u := (line.digital d n b).stable lo q 1
  rw [Nat.mul_one] at u
  exact u

theorem hit.flip : hit d n b (q+4)= !hit d n b q := by
  rw [hit,hit,launch.add,← period.next,period,
    show launch n b q+2^level (n+1)+flight d n+1=
      launch n b q+flight d n+1+2^level (n+1) by omega]
  exact Wake.digital d.live _ _

theorem change.stable : change d n b (q+4)=change d n b q := by
  have u : line d n b (q+4) 2= !line d n b q 2 := line.digital d n b 2 q
  rw [change,change,u,hit.flip]
  exact (show ∀ x y : Bool, ((!x) ^^ (!y))= (x ^^ y) by decide) _ _

def Ready (d : Device) (n b : Nat) := d.settle (level (n+1))≤b

theorem line.raw {n b : Nat} {d : Device} (h : Ready d n b) (q j : Nat) (lo : j≤2) :
    line d n b q j=ray d.row (launch n b q+delay d n j)
      (tap d.row d.a (level n+j)) := by
  have u := d.mono (show level n+j≤level (n+1) by rw [level.next];omega)
  have l := Nat.le_trans u h
  exact d.actual (Nat.le_trans l (by unfold launch;omega))

theorem control {n b : Nat} {d : Device} (h : Ready d n b) (q : Nat) :
    line d n b q 0=ray d.row (launch n b q) (address d n) := line.raw h q 0 (by decide)

theorem receiver {n b : Nat} {d : Device} (h : Ready d n b) (q : Nat) :
    line d n b q 2=ray d.row (launch n b q+flight d n) (address d (n+1)) := by
  rw [line.raw h _ _ (by decide),address,level.next]
  rfl

theorem answer {n b : Nat} {d : Device} (h : Ready d n b) (q : Nat) :
    hit d n b q=ray d.row (launch n b q+flight d n+1) (address d (n+1)) := by
  apply d.actual
  exact Nat.le_trans h (by unfold launch;omega)

theorem transmitted {n b : Nat} {d : Device} (h : Ready d n b) (q : Nat) :
    let X := ray d.row (launch n b q+flight d n)
    let k := address d (n+1)
    X (k-3)=change d n b q ∧ X (k-2)=change d n b q ∧ X (k-1)=false ∧
      ray d.row (launch n b q+flight d n+1) k=(X k ^^ change d n b q) := by
  let t := launch n b q+flight d n
  let k := address d (n+1)
  have g : Wake.Rail (ray d.row t) (period (n+1)) k :=
    d.stable (Nat.le_trans h (by unfold t launch;omega))
  have eq := g.write 0
  rw [Wake.start,← Carrier.add] at eq
  have u : change d n b q=ray d.row t (k-2) := by
    rw [change,receiver h,answer h]
    change (ray d.row t k ^^ ray d.row (t+1) k)=_
    rw [eq]
    simp [← Bool.xor_assoc]
  have a := g.twin 0
  have c := g.guard 0
  rw [Wake.start] at a c
  rw [u]
  exact ⟨a,rfl,c,eq⟩

end Rule30.Transit.Sweep
