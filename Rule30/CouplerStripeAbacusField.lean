import Rule30.CouplerStripeDuplexResult
import Rule30.Counter

/-! Two independent operands. A westbound phase register starts at
a distance controlled by the second operand. The two possible
alignments differ only at site one and in the position of that
same register. The east continuation after it can be arbitrary. -/
namespace Rule30.WriteChain.Abacus
open Strip Halo
open Rule30.Coupler
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)

def width (n : Nat) := n+3
def limit (n : Nat) := max 112 (Counter.tap (n+2))
def epoch (n : Nat) := 192+8*Counter.start (width n)
def origin (b : Nat) := 2*b+3+b%2
def head (b : Nat) := (b+1)/2
def port (b : Nat) : Int := 2*↑(head b)
def edge (n b : Nat) := origin b+limit n+1
def digit (v : Nat) := decide (v%2=1)
def phase (n a : Nat) := ray Counter.one (epoch n+a)

structure Loaded (x : Row) (n a b : Nat) : Prop where
  west : ∀j≤0,x j=stripe j
  parity : x 1=digit b
  incoming : ∀j : Int,1+↑(b%2:Nat)≤↑(origin b)+j → j≤limit n →
    x (↑(origin b)+j)=phase n a j

def row (n a b : Nat) : Row := fun j =>
  if j≤0 then stripe j else if j=1 then digit b else
  if j<edge n b then phase n a (j-↑(origin b)) else
  if j=edge n b then !stripe j else stripe j

theorem bounds (n : Nat) : 112≤limit n ∧ Counter.tap (n+2)≤limit n ∧
    Counter.start (width n)≤epoch n := by
  unfold limit epoch
  omega

theorem enclosed (n a b : Nat) :
    Loaded (row n a b) n a b ∧ Rim (row n a b) (edge n b) := by
  have g := bounds n
  have e : 2<edge n b := by unfold edge;omega
  constructor
  · refine ⟨fun _ l => if_pos l,rfl,?_⟩
    intro j l r
    rw [row,if_neg (by omega)]
    split
    · rename_i h
      have z : digit b=false := by simp [digit];omega
      rw [z,phase,(Counter.root.after _).blank _ (by unfold origin at h;omega)]
    rw [if_pos (by unfold edge;omega),show (↑(origin b):Int)+j-↑(origin b)=j by omega]
  refine ⟨?_,?_⟩
  · simp [row,show 0<(↑(edge n b):Int) by omega,show (↑(edge n b):Int)≠1 by omega,show edge n b≠0 by omega]
  intro j l
  rw [row,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]

variable {x : Row} {n a b : Nat}

/-- Interior register cells keep advancing until they meet the disturbance
from the controller. The statement includes every site in the protected
region, even between counter taps. -/
theorem Loaded.flight (h : Loaded x n a b) (t : Nat) (j : Int)
    (l : 1+↑(b%2:Nat)+2*↑t≤↑(origin b)+j) (r : j≤limit n) :
    run x t (↑(origin b)-↑t+j)=phase n (a+t) j := by
  have g := Duplex.shifted (a:=1+↑(b%2:Nat)-↑(origin b))
    (d:=(origin b:Int)) (b:=(limit n:Int)) (y:=phase n a)
    (fun j p q => h.incoming j (by omega) q) t (j-↑t) (by omega) (by omega)
  rw [show (↑(origin b):Int)-↑t+j=↑(origin b)+(j-↑t) by omega,g]
  unfold phase
  rw [←Nat.add_assoc,Carrier.add Counter.one (epoch n+a) t]
  rfl

theorem Loaded.contact (h : Loaded x n a b) (d : Nat) (j : Int)
    (l : 2*↑d≤j+2) (r : j≤limit n) :
    run x (b+d) (port b+3-↑d+j)=phase n (a+b+d) j := by
  rw [show port b+3-↑d+j=↑(origin b)-↑(b+d:Nat)+j by
    unfold port head origin;omega,Nat.add_assoc]
  exact h.flight _ _ (by unfold origin;omega) r

end Rule30.WriteChain.Abacus
