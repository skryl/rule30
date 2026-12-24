import Rule30.CouplerStripeSpliceDrive
import Rule30.CouplerStripeSplicePayload

/-! A finite installation. Only the cells west of the receiver
are programmed by inverse steps. Both receiver bits, all participating
sparse addresses and the surrounding carrier stay literal. -/
namespace Rule30.WriteChain.Splice
open Duplex (Bits Code Active First origin wire carrier base date signal read Report)
open Halo (Near)
open Strip
open Rule30.Coupler
open Coupler.Stripe (offset ray Tail Match)
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def source (k m : Nat) := (↑(pin m):Int)-↑(writeTime k)
def span (k w : Nat) := 2*writeTime k+12*w+12

def west (r : Bits) (k m : Nat) :=
  plan (source k m) (drive r) (writeTime k) (seed (arm m false []))

def field (r : Bits) (k m w : Nat) (y : Row) : Row := fun j =>
  let a := source k m
  if j<a then west r k m j
  else if j≤a+↑(span k w) then y (5+(j-a))
  else decide (j=a+↑(span k w)+1)

variable {p : Code} {i k : Nat}

theorem common (r : Bits) (k m w : Nat) (y : Row) :
    Near (field r k m w y) (west r k m) (source k m-1) := by
  intro j l
  simp only [field,if_pos (show j<source k m by omega)]

theorem east (r : Bits) (k m w : Nat) (y : Row) :
    Ended (field r k m w y) (source k m+↑(span k w)+1) := by
  constructor
  · simp only [field,if_neg (by omega : ¬source k m+↑(span k w)+1<source k m),
      if_neg (by omega : ¬source k m+↑(span k w)+1≤source k m+↑(span k w)),decide_true]
  intro j l
  simp only [field,if_neg (show ¬j<source k m by omega),
    if_neg (show ¬j≤source k m+↑(span k w) by omega),decide_eq_false (Int.ne_of_gt l)]

theorem literal (r : Bits) (k m w : Nat) (y : Row) (j : Int)
    (a : 0≤j) (l : j≤↑(span k w)) :
    field r k m w y (source k m+j)=y (5+j) := by
  unfold field
  dsimp only
  rw [if_neg (by omega),if_pos (by omega),show source k m+j-source k m=j by omega]

theorem throughout (r : Bits) (k m w : Nat) (y : Row) (t : Nat) (l : t≤writeTime k+1)
    (j : Int) (a : 0≤j) (b : j≤7) :
    ray (field r k m w y) t (source k m+j)=ray y t (5+j) := by
  let d := 5-source k m
  have g : Match (field r k m w y) (offset y d) (source k m+j) (1+2*t) := by
    intro e u v
    let s := e-source k m
    have z : e=source k m+s := by unfold s;omega
    rw [z,literal r k m w y s (by omega) (by unfold span;omega),offset]
    congr 1
    unfold d;omega
  rw [Stripe.cone (m:=1) (t:=t) g _ (Int.le_refl _) (by omega),
    ray,Stripe.offsetRun,offset,offset,ray,offset]
  congr 1
  unfold d;omega

theorem forced (m w : Nat) (h : First (Relay.tail p i) k) :
    Drives (field (p i) k m w (Relay.row p i)) (source k m) (drive (p i)) (writeTime k) := by
  intro t l
  have g := throughout (p i) k m w (Relay.row p i) t (by omega)
  have a := g 0 (by decide) (by decide)
  rw [Int.add_zero,Int.add_zero] at a
  rw [a,g 1 (by decide) (by decide)]
  exact history h t l

end Rule30.WriteChain.Splice
