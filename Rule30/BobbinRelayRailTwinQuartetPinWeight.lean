import Rule30.BobbinRelayRailTwinQuartetPinAlgebra

/-!
One bit per instruction selects a parity update. The new parity
controls the count increment in the same instruction. The clock
returns to phase six after the seven additional operations.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Quartet.Positive.Weight
open RingScan Carry Shadow.Control Counter Growth
open Op (swap turn carry)
set_option Elab.async false
set_option maxHeartbeats 3800000
set_option maxRecDepth 3500

def value (x : Bool) := if x then Label.b else Label.a
def gates : List Op := [swap,turn,turn,turn,carry,turn,swap]

theorem tick : ticks gates=1305 := rfl
theorem width : span gates=1750 := rfl

theorem start (x : Bool) : act true (act true (input x false))=value x := by
  cases x <;> rfl

theorem update (x b : Bool) :
    label gates (act b (value x))=value (x ^^ b) ∧
    raise gates (act b (value x))=(x ^^ b).toNat := by
  cases x <;> cases b <;> exact ⟨rfl,rfl⟩

def parity (f : Bits) (x : Bool) : Nat → Bool
  | 0 => x
  | k+1 => parity f x k ^^ f k

def tally (f : Bits) (x : Bool) : Nat → Nat
  | 0 => 0
  | k+1 => tally f x k + (parity f x (k+1)).toNat

def program (f : Bits) :=
  Slot.putBit true (Slot.putBit true (Slot.code gates f 0))
def ray (n k : Nat) := n+5252+4376*k
def tickAt (t k : Nat) := t+3930+3270*k
def tail (f : Bits) (k r : Nat) := Slot.tape gates f k r

variable {x : Tape} {n : Nat} {f : Bits}

theorem initial (h : drop x n=Stream.deck (program f) 0 6) (k : Nat) :
    drop x (ray n k)=tail f k 6 := by
  induction k with
  | zero =>
    rw [ray,Nat.mul_zero,Nat.add_zero,Rec.split,h,program,
      show 5252=2626+2626 by rfl,Rec.split,Slot.advance,Slot.advance]
    rfl
  | succ k ih =>
    have e := Slot.later gates f k (by rw [tick])
    rw [width] at e
    rw [show ray n (k+1)=ray n k+4376 by unfold ray;omega,Rec.split,ih]
    exact e

theorem projection (h : drop x n=Stream.deck (program f) 0 6) (k j : Nat) (l : j<4376) :
    x (ray n k+j)=if j=222 ∨ j=225 then f k else Slot.template gates j := by
  have e := Slot.encoded gates f k j (by rw [width];exact l)
  exact (congrFun (initial h k) j).trans e

theorem periodic (h : drop x n=Stream.deck (program f) 0 6) (k p : Nat)
    (e : ∀j,k≤j → f (j+p)=f j) : ∀i,ray n k≤i → x (i+4376*p)=x i := by
  intro i l
  let m := (i-(n+5252))/4376
  let r := (i-(n+5252))%4376
  have u : r<4376 := by unfold r;omega
  have v : ray n m+r=i := by unfold ray at *;unfold m r;omega
  have d : ray n (m+p)+r=i+4376*p := by unfold ray at *;omega
  have q := projection h (m+p) r u
  rw [d,e _ (by unfold ray at *;omega),←projection h m r u,v] at q
  exact q

def high : Bits := fun _=>true

theorem alternating (a : Bool) (k : Nat) :
    parity high a (2*k)=a ∧ tally high a (2*k)=k := by
  induction k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    rw [Nat.mul_succ,show 2*k+2=2*k+1+1 by rfl,tally,tally,parity,parity,ih.1,ih.2]
    cases a <;> simp [high]

def seed (a : Bool) (f : Bits) := Stream.start (program f) a false

theorem wire (a : Bool) (f : Bits) (k j : Nat) (l : j<4376) :
    seed a f (ray 1223 k+j)=if j=222 ∨ j=225 then f k else Slot.template gates j :=
  projection (Stream.initial (program f) a false) k j l

theorem exterior (a : Bool) :
    ∀j,6475≤j → seed a high (j+4376)=seed a high j :=
  periodic (Stream.initial (program high) a false) 0 1 (fun _ _=>rfl)

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Quartet.Positive.Weight
