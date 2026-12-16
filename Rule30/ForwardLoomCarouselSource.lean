import Rule30.ForwardLoomCarouselLogic
import Rule30.ForwardLoomBraidScanPatch

/-! Compiling a source cell at arbitrary given depth. The program
branches on raw input bits only. The same raw site can be queried many
times. The two live earlier answers survive each entire call. -/
namespace Rule30.ForwardLoom.Carousel
open HiddenTile.Holly
open Recurrent (frame)
open Braid.Scan (step110 rule110)

def layer (v : Row) : Nat → Row
  | 0 => v
  | d+1 => step110 (layer v d)

def combine (x y z : Code) := z ++ y ++ both (x ++ ask true) (both y z)
def source (v : Row) : Nat → Int → Code
  | 0,i => ask (v i)
  | d+1,i => combine (source v d (i-1)) (source v d i) (source v d (i+1))

def latency : Nat → Nat
  | 0 => 57
  | d+1 => 12*latency d+1854

theorem combines {x y z : Code} {a b c : Bool}
    (g : Raises x a) (h : Raises y b) (k : Raises z c) :
    Raises (combine x y z) (rule110 a b c) := by
  have t : ∀a b c : Bool,
      rule110 a b c=((c ^^ b) ^^ ((a ^^ true) && (b && c))) := by decide +kernel
  rw [t a b c]
  exact (k.parity h).parity ((g.parity (asked true)).product (h.product k))

theorem sourceCost (v : Row) (d : Nat) (i : Int) : cost (source v d i)=latency d := by
  induction d generalizing i with
  | zero => exact askCost _
  | succ d ih =>
    rw [source,combine,cost.add,cost.add,bothCost,cost.add,bothCost,askCost,ih,ih,ih,latency]
    omega

theorem computes (v : Row) (d : Nat) (i : Int) :
    Raises (source v d i) (layer v d i) := by
  induction d generalizing i with
  | zero => exact asked _
  | succ d ih => exact combines (ih (i-1)) (ih i) (ih (i+1))

theorem depends {v w : Row} {d : Nat} {i : Int}
    (h : ∀j,i-↑d≤j → j≤i+↑d → v j=w j) :
    source v d i=source w d i := by
  induction d generalizing i with
  | zero => rw [source,source,h i (by omega) (by omega)]
  | succ d ih =>
    rw [source,source]
    rw [ih (i:=i-1) (by intros;apply h <;> omega),ih (i:=i) (by intros;apply h <;> omega),
      ih (i:=i+1) (by intros;apply h <;> omega)]

theorem raised {x y : Row} {a b c : Bool} {v : Row} {d : Nat} {i : Int}
    (g : Packet x (load (source v d i) y) (bits a b c)) :
    Packet (frame x (latency d)) y (bits a b (c ^^ layer v d i)) := by
  have h := Held.step g
  rw [sourceCost,computes v d i _ _ _] at h
  exact h

end Rule30.ForwardLoom.Carousel
