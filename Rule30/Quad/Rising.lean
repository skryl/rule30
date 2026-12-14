import Rule30.Quad.ParityMediate
import Rule30.Quad.RemoteReplay

/-!
Transport a writable bounded part of an actual computation to an
arbitrarily far later position. The comparison changes a single
cell at that position and evolves normally to the next location.
-/
namespace Rule30.Quad.Rising
open Remote.Store (Same view view_run blank)
open Fresh (assign)

def Bounded (x : Row) (r : Nat) := ∀ j>(r:Int), x j=false

def delay (m : Nat) := 2^m
def shift (x : Row) (z : Nat) := view x ↑z

variable {x y u v : Row} {m n r z t k : Nat} {j : Int}

theorem Bounded.after (h : Bounded x r) (t : Nat) : Bounded (run x t) (r+t) := by
  intro i hi
  exact blank x r h t i (by omega)

theorem Bounded.replace (h : Bounded x r) (k : Int) (hk : k≤r) (b : Bool) :
    Bounded (assign x k b) r := by
  intro i hi
  rw [assign,if_neg (by omega)]
  exact h i hi

theorem shifted (h : Bounded x r) (deep : (r:Int)-j<m) :
    Same (shift (run x (delay m)) (delay m)) x j := by
  intro i hi
  have p := Cascade.prefix_period x ↑r h m 0 (↑r-i) (by omega)
  rw [Nat.zero_add,Cascade.frame,Cascade.frame,run,Int.natCast_zero,Int.add_zero,
    show (r:Int)+↑(2^m:Nat)-(↑r-i)=↑(2^m:Nat)+i by omega,show (r:Int)-(↑r-i)=i by omega] at p
  exact p

theorem compose (h : Same (shift x z) y j)
    (b : Bounded x (r+z)) (deep : (r:Int)-j<m) :
    Same (shift (run x (delay m)) (z+delay m)) y j := by
  have w := shifted (j:=(z:Int)+j) b (m:=m) (by omega)
  intro i hi
  have a := w (↑z+i) (by omega)
  rw [shift,view,show (↑(delay m):Int)+(↑z+i)=↑(z+delay m)+i by omega] at a
  exact a.trans (h _ hi)

theorem travel (h : Same (shift x z) y j)
    (b : Bounded x (r+z)) (deep : (r:Int)-j<m) (q : Nat) :
    Same (shift (run x (delay m*q)) (z+delay m*q)) y j := by
  induction q with
  | zero => simpa [run] using h
  | succ q ih =>
    rw [Nat.mul_succ,run_add,←Nat.add_assoc]
    apply compose (r:=r) ih _ deep
    rw [←Nat.add_assoc,Nat.add_assoc r z]
    simpa [Nat.add_assoc] using b.after (delay m*q)

theorem onward (h : Same (shift x z) y j) (t : Nat) :
    Same (shift (run x t) z) (run y t) (j+↑t) := by
  have q := h.after t
  rw [shift,view_run] at q
  exact q

theorem replace (h : Same (shift x z) y j) (p : Int) (b : Bool) :
    Same (shift (assign x (↑z+p) b) z) (assign y p b) j := by
  intro i hi
  change assign x _ _ (↑z+i)=_
  rw [assign,assign]
  split
  · rename_i e
    rw [if_pos (by omega)]
  rw [if_neg (by omega)]
  exact h i hi

end Rule30.Quad.Rising
