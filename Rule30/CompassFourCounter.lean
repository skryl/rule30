import Rule30.CompassFourMemory

/-!
One four-bit program with a canonical unbounded extension. X has
four values, Y ranges over the naturals. Y's parity can reverse
an X step. X=0 increments Y, X=2 toggles its lowest bit and odd X
holds Y. All states occur. Starting from any one of them, every
512-tick return is again the entire physical encoding of the pair.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Four.Counter
open Ruler
open Memory (snapshot)

def program : Program where
  d := true
  b d := !d
  a d b := d && !b
  c d b a := !d && b && !a

def key : Key := 0x4111
def start : State := ⟨true,false,false,false⟩

theorem compiled : program.compile=key := by decide +kernel

structure Registers where
  x : Fin 4
  b : Bool
  high : Nat
  deriving DecidableEq, Repr

def Registers.y (p : Registers) := 2*p.high+p.b.toNat

def input (x : Fin 4) (y : Nat) : Registers := ⟨x,decide (y%2=1),y/2⟩

private theorem odd_digit (n : Nat) : (decide (n%2=1)).toNat=n%2 := by
  by_cases h : n%2=1
  · rw [decide_eq_true h,h]; rfl
  rw [decide_eq_false h,show n%2=0 by omega];rfl

theorem input.exact (x : Fin 4) (y : Nat) : (input x y).x=x ∧ (input x y).y=y := by
  refine ⟨rfl,?_⟩
  unfold Registers.y input
  simp [odd_digit]
  omega

def advance (x : Fin 4) (b : Bool) : Fin 4 :=
  ⟨(x.val+(if x.val%2=1 ∧ b then 3 else 1))%4,by omega⟩

def next (p : Registers) : Registers where
  x := advance p.x p.b
  b := p.b ^^ decide (p.x.val%2=0)
  high := p.high + (if p.x.val=0 ∧ p.b then 1 else 0)

/-- The arithmetic instruction uses only X and the low bit of Y. -/
theorem arithmetic (p : Registers) :
    (next p).x.val=(p.x.val+(if p.x.val%2=1 ∧ p.y%2=1 then 3 else 1))%4 ∧
    (next p).y=if p.x.val=0 then p.y+1 else if p.x.val=2 then
      (if p.y%2=0 then p.y+1 else p.y-1) else p.y := by
  rcases p with ⟨⟨x,h⟩,b,n⟩
  have u : x=0 ∨ x=1 ∨ x=2 ∨ x=3 := by omega
  rcases u with rfl|rfl|rfl|rfl <;> cases b <;>
    simp [next,advance,Registers.y,Bool.toNat,Fin.ext_iff] <;> omega

/-- Position of (X, Y.low) within one eight-round group. -/
def place (x : Fin 4) (b : Bool) : Nat :=
  match x with
  | 0 => if b then 7 else 5
  | 1 => if b then 6 else 0
  | 2 => if b then 3 else 1
  | 3 => if b then 2 else 4

def rank (p : Registers) := 8*p.high+place p.x p.b

theorem rank.next (p : Registers) : rank (Counter.next p)=rank p+1 := by
  have table (x : Fin 4) (b : Bool) :
      8*(if x.val=0 ∧ b then 1 else 0)+place (advance x b) (b ^^ decide (x.val%2=0))=
        place x b+1 := by decide +revert +kernel
  rw [rank,rank,Counter.next]
  simp only [Nat.mul_add,Nat.add_assoc,table]

def Registers.raw (p : Registers) : State :=
  ⟨decide (p.x.val%2=1),p.b,decide (2≤p.x.val),decide (p.high%2=1)⟩

def horizontal (s : State) : Fin 4 := ⟨2*s.a.toNat+s.d.toNat,by
  cases s.a <;> cases s.d <;> decide⟩

def low (s : State) := 2*s.c.toNat+s.b.toNat
def phase (s : State) := 8*s.c.toNat+place (horizontal s) s.b

theorem raw.x (p : Registers) : horizontal p.raw=p.x := by
  have e (x : Fin 4) : horizontal ⟨decide (x.val%2=1),false,decide (2≤x.val),false⟩=x := by
    decide +revert +kernel
  exact e p.x

theorem raw.y (p : Registers) : p.y=4*(p.high/2)+low p.raw ∧ low p.raw<4 := by
  unfold low Registers.raw Registers.y
  simp only [odd_digit]
  cases p.b <;> simp <;> omega

theorem splitRank (p : Registers) : rank p=16*(p.high/2)+phase p.raw := by
  rw [rank,phase,raw.x]
  simp only [Registers.raw,odd_digit]
  omega

theorem raw.phase (s : State) : orbit key start (phase s)=s := by
  rcases s with ⟨d,b,a,c⟩
  decide +revert +kernel

def install (p : Registers) : Row := snapshot key start (rank p)

theorem install.blank (p : Registers) (j : Int)
    (out : j< -1024*(rank p:Int) ∨ 54≤j) : install p j=false :=
  snapshot.blank _ _ _ _ out

theorem install.ready (p : Registers) : Ready (install p) key p.raw := by
  rw [install,splitRank,snapshot,Nat.mul_add,add]
  have h := (snapshot.ready key start (p.high/2)).forever (phase p.raw)
  rw [raw.phase] at h
  exact h

/-- The simulation invariant holds on the whole line. -/
theorem install.next (p : Registers) : frame (install p) 512=install (Counter.next p) := by
  rw [install,install,rank.next,snapshot,snapshot,Nat.mul_succ,← add]

def states (p : Registers) : Nat → Registers
  | 0 => p
  | n+1 => next (states p n)

theorem forever (p : Registers) (n : Nat) :
    frame (install p) (512*n)=install (states p n) := by
  induction n with
  | zero => rw [Nat.mul_zero,origin,states]
  | succ n ih => rw [Nat.mul_succ,add,ih,install.next,states]

theorem registers (p : Registers) (n : Nat) :
    let z := frame (install p) (512*n)
    Ready z key (read z) ∧ horizontal (read z)=(states p n).x ∧
      low (read z)=(states p n).y%4 := by
  dsimp only
  rw [forever]
  have h := install.ready (states p n)
  have y := raw.y (states p n)
  rw [h.bits,raw.x]
  exact ⟨h,rfl,by omega⟩

end Rule30.Rotor.Front.Pair.Compass.Four.Counter
