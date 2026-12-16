import Rule30.TagRelayApexBobbin
import Rule30.RecurrentWrite

/-! A four-cell decoder for the whole FIFO state. On every occupied
word site 179 tests the second slot for residue two and site 201
tests the head for residue three. -/
namespace Rule30.TagRelay.Apex.Bobbin
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Nibble Ready)
open HiddenTile.Ivy.Fifo (Word)
open ForwardLoom.Bobbin.Fifo (State scan pop)
open Rule30.Packet (Has)
open Routing.Op (LeftEq)
open Fir (view)
set_option maxHeartbeats 2000000

def sample (x : Row) (n : Nat) := run x (visit*n+17132)
def key (z : Row) := (z 179).toNat+2*(z 192).toNat+4*(z 197).toNat+8*(z 205).toNat
def decode (z : Row) : State :=
  match key z with
  | 0 => ⟨0,[4]⟩
  | 12 => ⟨0,[2,3]⟩
  | 4 => ⟨0,[3,1]⟩
  | 10 => ⟨1,[1]⟩
  | 14 => ⟨1,[3]⟩
  | 13 => ⟨0,[2,2]⟩
  | 6 => ⟨0,[2,1]⟩
  | 8 => ⟨0,[1,1]⟩
  | 5 => ⟨0,[1,2]⟩
  | _ => ⟨2,[]⟩

def model (i : Nibble) : Row := fun j => (message i).testBit (j-179).toNat

variable {x y : Row} {i : Nibble} {w : Word}

theorem received (g : Ready x (step.issue spins y) i) :
    LeftEq (view (run x 17132) 179) (Land.supply (carry spins y)) ∧
    Has (view (run x 17132) 179) 0 38 (message i) := by
  have h := message_at (y:=Land.supply (carry spins y)) g (far spins)
  rwa [show 3522+10*distance spins=17132 by decide,
    show (distance spins:Int)-1182=179 by decide] at h

theorem bits (g : Ready x (step.issue spins y) i) (j : Int) (l : 179≤j) (u : j<217) :
    run x 17132 j=model i j := by
  have a := (received g).2 (j-179).toNat (by omega)
  rw [view,Int.zero_add,show (179:Int)+↑(j-179).toNat=j by omega] at a
  exact a.symm

theorem decode_eq (a : x 179=y 179) (b : x 192=y 192) (c : x 197=y 197)
    (d : x 205=y 205) : decode x=decode y := by
  have e : key x=key y := by rw [key,key,a,b,c,d]
  unfold decode
  rw [e]

theorem tables (i : Nibble) (h : i∈labels) :
    decode (model i)=state i ∧
    ((state i).ones≠[] →
      ((model i 179=true ↔ (state i).ones[1]?=some 2) ∧
       (model i 201=true ↔ (state i).ones.head?=some 3))) := by decide +revert +kernel

theorem values (g : Ready x (step.issue spins y) i) (h : i∈labels) :
    decode (run x 17132)=state i := by
  rw [←(tables i h).1]
  apply decode_eq <;> apply bits g <;> decide

theorem reading (g : Prepared x i) (h : i∈labels) (n : Nat) :
    decode (sample x n)=state (position i n) := by
  rw [sample,run_add]
  exact values (launch (ready g n)) (fifo h n).1

theorem advance (g : Prepared x i) (h : i∈labels) (n : Nat) :
    decode (sample x (n+1))=pop (decode (sample x n)) := by
  rw [reading g h,reading g h,next]
  exact (chart _ (fifo h n).1).2.1

/-- The incoming tape is scanned once. Every subsequent sample returns
all residues and the write position at the corresponding raw command. -/
theorem source_read (g : Prepared x i) (h : i∈labels) (e : scan 0 w=state i) (n : Nat) :
    decode (sample x n)=ForwardLoom.Bobbin.Fifo.read w (Source.date w n) := by
  rw [Source.current,e,reading g h,(fifo h n).2]

theorem raw (g : Prepared x i) (h : i∈labels) (n : Nat)
    (a : (decode (sample x n)).ones≠[]) :
    (sample x n 179=true ↔ (decode (sample x n)).ones[1]?=some 2) ∧
    (sample x n 201=true ↔ (decode (sample x n)).ones.head?=some 3) := by
  rw [reading g h] at a ⊢
  have b := bits (launch (ready g n))
  rw [sample,run_add,b 179 (by decide) (by decide),b 201 (by decide) (by decide)]
  exact (tables _ (fifo h n).1).2 a

end Rule30.TagRelay.Apex.Bobbin
