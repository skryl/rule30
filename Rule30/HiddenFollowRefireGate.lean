import Rule30.HiddenFollowRefireCheck

/-!
On a single ordinary orbit the first pulse time depends only on A.
The second depends on A and the separate bit B and then persists
on every passage of an arbitrary remaining relay tape.
-/
namespace Rule30.HiddenFollow.Loop.Refire.Gate
open HiddenTile HiddenTile.Relay
open Ruler (frame)

def row (g : Gate) (a b : Bool) (w : Data) : Row :=
  fun i => if i< g.origin then braid (Relay.tags w) 50 (i-g.origin)
           else (g.seed a b).testBit (i-g.origin).toNat

theorem placed (g : Gate) (a b : Bool) (w : Data) :
    East (g.row a b w) g.origin (g.seed a b) := by
  intro k
  rw [row,if_neg (by omega),show (g.origin+↑k-g.origin).toNat=k by omega]

theorem idle (g : Gate) (a b : Bool) (w : Data) : Cold (g.row a b w) g.origin w 50 := by
  intro i l
  rw [row,if_pos l]

theorem top (g : Gate) (a b : Bool) (w : Data) :
    East (g.row a b w) (-78) (leading a) := by
  intro k
  have e : g.origin= -78-↑g.width := rfl
  rw [show (-78:Int)+↑k= g.origin+↑(k+g.width:Nat) by omega,placed,seed,
    Nat.testBit_two_pow_mul_add _ (fit g b).1,if_neg (by omega),
    Nat.add_sub_cancel]

theorem controls (g : Gate) (a b : Bool) (w : Data) (i : Int) :
    g.row a b w i=if i=13 then a else if i= g.origin+↑g.input then b
      else g.row false false w i := by
  have l := (fit g b).2
  have o : g.origin= -78-↑g.width := rfl
  by_cases u : i< g.origin
  · rw [row,if_pos u,if_neg (by omega),if_neg (by omega),row,if_pos u]
  by_cases s : i< -78
  · have low (a b : Bool) :
        g.row a b w i=if (i-g.origin).toNat=g.input then b else g.base.testBit (i-g.origin).toNat := by
      rw [row,if_neg u,seed,Nat.testBit_two_pow_mul_add _ (fit g b).1,if_pos (by omega),
        body,Cascade.change_bit]
    rw [low,low,if_neg (show i≠13 by omega)]
    by_cases e : i= g.origin+↑g.input
    · rw [if_pos e,if_pos (by omega)]
    rw [if_neg e,if_neg (by omega),if_neg (by omega)]
  have v (a b : Bool) :
      g.row a b w i=(leading a).testBit (i+78).toNat := by
    have z := g.top a b w (i+78).toNat
    rwa [show (-78:Int)+↑(i+78).toNat=i by omega] at z
  rw [v,v,leading,leading,Cascade.change_bit,Cascade.change_bit]
  by_cases e : i=13
  · rw [if_pos e,if_pos (by omega)]
  rw [if_neg e,if_neg (show i≠ g.origin+↑g.input by omega),if_neg (by omega),if_neg (by omega)]

theorem west (g : Gate) (a b : Bool) (w : List Bool) (i : Int)
    (l : i< g.origin-78*↑w.length) :
    g.row a b (stream w) i=lane false 50 (i-g.origin) := by
  rw [row,if_pos (by omega),braid,Relay.tags]
  have e : stream w ((-1-(i-g.origin)/26).toNat/3)=false := by
    rw [stream,List.getElem?_eq_none (by omega)];rfl
  simp [e]

theorem east (g : Gate) (a b : Bool) (w : Data) (i : Int) (l : 44≤i) :
    g.row a b w i=false := by
  have s : ∀ a, leading a<2^122 := by decide +kernel
  rw [show i= -78+↑(i+78).toNat by omega,top]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (s a)
    (Nat.pow_le_pow_right (by decide) (by omega)))

theorem first (g : Gate) (a b : Bool) (w : Data) :
    Pulse (g.row a b w) (-78) (arrival a) :=
  (g.top a b w).pulse (first_check a)

theorem again (g : Gate) (a b : Bool) (w : Data) :
    Pulse (g.row a b w) g.origin (g.second a b) :=
  (g.placed a b w).pulse (second_check g a b)

theorem forever (g : Gate) (a b : Bool) (w : Data) (n : Nat) :
    Warm (frame (g.row a b w) (g.second a b+68*n)) (g.origin-78*↑n)
      (fun i => w (i+n)) := by
  rw [Ruler.add]
  exact ((g.placed a b w).warm (g.idle a b w) (second_check g a b)).travel n

end Rule30.HiddenFollow.Loop.Refire.Gate
