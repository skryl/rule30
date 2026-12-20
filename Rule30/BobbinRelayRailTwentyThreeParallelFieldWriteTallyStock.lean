import Rule30.BobbinRelayRailTwentyThreeParallelFieldWriteTallyPin

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
A finite or infinite sign stream and an independently variable
operand stream. Their literal raw layout has a fixed 336-site
stride. No future carry or result enters a slot.
-/

namespace Field.Write.Tally
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x y s : Tape} {n i j k : Nat} {b c d sub : Bool}


def rules (m a : Bits) (j : Nat) : Tape := fun i =>
  block (m (j+i/336)) (a (j+i/336)) empty (i%336)

def board (m a : Bits) (c : Bool) :=
  Rec.concat (Field.head c).testBit 16 (rules m a 0)
def port (j : Nat) := 16+336*j

theorem localBlock (sub d : Bool) (s t : Tape) (j : Nat) (l : j<336) :
    block sub d s j=block sub d t j := by
  rw [block,block,prefixTape,prefixTape,prefixTape,prefixTape,Rec.concat,Rec.concat]
  split
  · rfl
  rw [load,load,Rec.concat,Rec.concat]
  split
  · rfl
  exact Field.early _ _ _ _ (by rw [span,show extent false=14 by rfl] at *;omega)

theorem blocks (sub d : Bool) (s : Tape) : drop (block sub d s) 336=s := by
  have h := endStock (n:=0) (x:=block sub d s) (sub:=sub) (d:=d) (s:=s)
  exact h (by funext i;rw [drop,Nat.zero_add])

variable (m a : Bits)

theorem expose (j : Nat) : rules m a j=block (m j) (a j) (rules m a (j+1)) := by
  funext i
  by_cases l : i<336
  · rw [rules,Nat.div_eq_of_lt l,Nat.add_zero,Nat.mod_eq_of_lt l]
    exact localBlock _ _ _ _ _ l
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 336≤i)
  have t := congrFun (blocks (m j) (a j) (rules m a (j+1))) r
  rw [drop] at t
  rw [t,rules,rules,show j+(336+r)/336=j+1+r/336 by omega,show (336+r)%336=r%336 by omega]

theorem stable (j : Nat) : Stable (rules m a j) := by
  unfold Stable
  funext i
  induction i using Nat.strongRecOn generalizing j with
  | ind i ih =>
    rw [expose m a j,block,passiveAll,passive,passiveAll]
    by_cases l : i<336
    · exact localBlock _ _ _ _ _ l
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 336≤i)
    change drop (block (m j) (a j) _) 336 r=drop (block (m j) (a j) _) 336 r
    rw [blocks,blocks]
    exact ih r (by omega) _

variable (c : Bool)

theorem boot : Running (board m a c) 16 0 c ∧ drop (board m a c) 16=rules m a 0 := by
  have t : Window (board m a c) 0 (14+2) (Field.head c).testBit := by
    intro i l
    rw [Nat.zero_add]
    exact if_pos l
  refine ⟨⟨rfl,⟨Live.fits_ok t ?_⟩⟩,Rec.tail _ _ _⟩
  cases c <;> decide +kernel

theorem literal (j : Nat) : drop (board m a c) (port j)=block (m j) (a j) (rules m a (j+1)) := by
  rw [port,Rec.split,(boot m a c).2,←expose]
  funext i
  rw [drop,rules,rules,show 0+(336*j+i)/336=j+i/336 by omega,
    show (336*j+i)%336=i%336 by omega]

theorem periodic (j p : Nat)
    (hm : ∀u≥j,m (u+p)=m u) (ha : ∀u≥j,a (u+p)=a u)
    (r : Nat) (l : port j≤r) :
    board m a c (r+336*p)=board m a c r := by
  unfold port at l
  rw [board,Rec.concat,Rec.concat,if_neg (by omega),if_neg (by omega),rules,rules,
    show (r+336*p-16)%336=(r-16)%336 by omega,
    show 0+(r+336*p-16)/336=0+(r-16)/336+p by omega,hm _ (by omega),ha _ (by omega)]

end Field.Write.Tally

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
