import Rule30.PacketDiagonal

/-!
Preparing the diagonal packet code. Only the four header cells and
a fixed mask in the first packet depend on the initial register.
Every input has the same blank right tail.
-/
namespace Rule30.Diagonal.Packets
open Packet Plan.Packed
open Forward (Op packet state Ready)
open GrowingWord (append two three)
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def pre (c : Op) (x : Bool) :=
  (evolve (join 1 456 (packet c) (packet 0)) 10 &&& ones 456) ^^^
    (if x then 0xb6c0 <<< 440 else 0)

def seed (x : Bool) (w : Stream) : Row := fun i =>
  if 0 ≤ i then false else
  if -4 ≤ i then (state (!x)).testBit (i+4).toNat else
  let offset := (-i-5).toNat
  let k := offset/456
  (pre (w k) (if k=0 then x else false)).testBit (455-offset%456)

def input (x : Bool) (w : Stream) := append [two,three] (marked x w)

theorem blank (x : Bool) (w : Stream) : Blank (seed x w) := by
  intro i hi
  exact if_pos (by omega)

private theorem header (x : Bool) (w : Stream) :
    Has (seed x w) (-4) 8 (state (!x)) := by
  intro i hi
  rw [seed]
  by_cases h : i<4
  · rw [if_neg (by omega),if_pos (by omega),show (-4+(i:Int)+4).toNat=i by omega]
  rw [if_pos (by omega)]
  exact (show ∀ b : Bool, ∀ j : Fin 8, 4 ≤ j.val → (state (!b)).testBit j.val = false by
    decide +kernel) x ⟨i,hi⟩ (by dsimp only;omega)

private theorem body (x : Bool) (w : Stream) (k : Nat) :
    Has (seed x w) (-4-456*(↑k+1)) 456 (pre (w k) (if k=0 then x else false)) := by
  intro i hi
  rw [seed,if_neg (show ¬ 0 ≤ -4-456*((k:Int)+1)+i by omega),
    if_neg (show ¬ -4 ≤ -4-456*((k:Int)+1)+i by omega)]
  dsimp only
  rw [show (-(-4-456*((k:Int)+1)+i)-5).toNat/456=k by omega,
    show 455-(-(-4-456*((k:Int)+1)+i)-5).toNat%456=i by omega]

private theorem top (c : Op) (x : Bool) :
    agree 4 (evolve (state (!x)) 2) (state x) = true ∧
    agree 456 (evolve (join 1 456 (pre c x) (state (!x))) 2) (packet c) = true := by
  decide +revert +kernel

private theorem below (c d : Op) (b : Bool) :
    agree 456 (evolve (join 1 456 (pre c false) (pre d b)) 2) (packet c) = true := by
  decide +revert +kernel

/-- Two ordinary ticks set the register and every packet. -/
theorem prepared (x : Bool) (w : Stream) :
    Ready (run (seed x w) 2) (-2) x w := by
  constructor
  · exact ((header x w).after (m:=4) 2 (by decide)).replace (Nat.le_refl _) (top 0 x).1
  intro k
  change Has _ (-2-456*(↑k+1)) 456 (packet (w k))
  rw [show -2-456*((k:Int)+1) = -4-456*(↑k+1)+↑(2:Nat) by omega]
  cases k with
  | zero =>
    have h := (body x w 0).append (m:=8) (b:=state (!x)) (header x w)
    exact (h.after (m:=456) 2 (by decide)).replace (Nat.le_refl _) (top _ x).2
  | succ k =>
    have h := (body x w (k+1)).append (m:=456) (b:=pre (w k) (if k=0 then x else false))
      (by rw [show -4-456*(↑(k+1:Nat)+1)+↑(456:Nat) = -4-456*(↑k+1) by omega]
          exact body x w k)
    exact (h.after (m:=456) 2 (by decide)).replace (Nat.le_refl _) (below _ _ _)

theorem tailAt (r : Row) (s m i : Nat) :
    pairAt r s (m+i) = readAt (run r (s+m)) (↑s-↑m) i := by
  rw [Sweep.physical,readAt,← run_add]
  congr 2 <;> omega

/-- The actual initial diagonal is exactly 23 followed by the
register and command suffix. -/
theorem initial (x : Bool) (w : Stream) : pairAt (seed x w) 0 = input x w := by
  funext i
  match i with
  | 0 | 1 => cases x <;> rfl
  | i+2 =>
    rw [Nat.add_comm,tailAt,input,show 2 = [two,three].length from rfl,GrowingWord.beyond]
    exact diagonal (prepared x w) i

/-- Pull all powers of the transducer back to the same physical row. -/
theorem physical (x : Bool) (w : Stream) (t : Nat) :
    pairAt (seed x w) t = powers (input x w) t := by
  simpa only [Nat.zero_add,initial] using Sweep.orbit (blank x w) 0 t

end Rule30.Diagonal.Packets
