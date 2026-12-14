import Rule30.Packet

/-!
A 137-cell intervention in the period-17 array. At tick 85 a
24-cell interface contains a NAND result, the third input and
redundancy. At tick 101 the next NAND has been computed from the
first. Every cell to either side of the patch is arbitrary.
-/
namespace Rule30.TileCascade
open Packet Plan.Packed

def nand (x y : Bool) := !(x && y)

/-- The three input masks are disjoint. Each physical bit starts
constant or depends on just one argument. Input x occurs once. -/
def patch (x y c : Bool) : Nat :=
  0x14f1b4f7b82d3deca50daf150e213deca50 ^^^
  (if x then 1 <<< 93 else 0) ^^^
  (if y then 0xe42d497ddffd2935000000000000000 else 0) ^^^
  (if c then 3 else 0)

theorem disjoint :
    ((1:Nat) <<< 93) &&& 0xe42d497ddffd2935000000000000000 = 0 ∧
    ((1:Nat) <<< 93) &&& 3 = 0 ∧
    (0xe42d497ddffd2935000000000000000:Nat) &&& 3 = 0 := by decide

/-- Only bit 19 is assigned z. The three high bits may independently
of z occupy either of the two observed backup patterns. -/
def port (z c backup : Bool) : Nat :=
  0x36ca50 ^^^ (if z then 1 <<< 19 else 0) ^^^
  (if c then 3 else 0) ^^^ (if backup then 0xe00000 else 0)

theorem literal (z c backup : Bool) : (port z c backup).testBit 19 = z ∧
    (port z c backup).testBit 0 = c := by decide +revert +kernel

theorem single (c backup : Bool) :
    port true c backup ^^^ port false c backup = 1 <<< 19 := by decide +revert +kernel

private def lengths (n a : Nat) : Nat → List Nat
  | 0 => []
  | k+1 =>
    let keep := n-loss ((a >>> (n-6)) &&& 63)
    keep :: lengths keep (evolve (a &&& ones n) 3) k

private theorem length_lengths (n a k : Nat) : (lengths n a k).length = k := by
  induction k generalizing n a with
  | zero => rfl
  | succ k ih => rw [lengths,List.length_cons,ih]

private theorem checked {x : Row} {j : Int} {n a t k b : Nat} (h : Has x j n a)
    (certificate : check (evolve a (3*t)) (k+2) n a (lengths n a t) = true)
    (final : agree k (evolve (evolve a (3*t)) 1) b = true) :
    Has (run x (3*t+1)) (j+↑(3*t+1:Nat)) k b := by
  have pre := h.checked certificate
  rw [length_lengths] at pre
  have out := (pre.after (m:=k) 1 (by omega)).replace (Nat.le_refl _) final
  rw [← run_add,Int.add_assoc] at out
  simpa only [Int.natCast_add] using out

set_option maxHeartbeats 4000000 in
private theorem first_ok (x y c : Bool) :
    check (evolve (patch x y c) (3*28)) 26 137 (patch x y c) (lengths 137 (patch x y c) 28)
      = true ∧
    agree 24 (evolve (evolve (patch x y c) (3*28)) 1) (port (nand x y) c (nand x y)) = true := by
  decide +revert +kernel

private theorem second_ok (z c b : Bool) :
    check (evolve (port z c b) (3*5)) 3 24 (port z c b) (lengths 24 (port z c b) 5) = true ∧
    agree 1 (evolve (evolve (port z c b) (3*5)) 1) (if nand z c then 1 else 0) = true := by
  decide +revert +kernel

variable {r : Row} {i : Int} {x y c z b : Bool}

/-- At the interface, all previous information is reduced to the
first NAND and the unconsumed third input. -/
theorem first (h : Has r i 137 (patch x y c)) :
    Has (run r 85) (i+85) 24 (port (nand x y) c (nand x y)) :=
  checked (t:=28) h (first_ok x y c).1 (first_ok x y c).2

/-- The second gate works uniformly in the backup pattern. The two
cases of z with fixed backup differ at exactly one physical site. -/
theorem second (h : Has r i 24 (port z c b)) :
    run r 16 (i+16) = nand z c := by
  have out := checked (t:=5) h (second_ok z c b).1 (second_ok z c b).2
  have eq := out 0 (by decide)
  cases hn : nand z c <;> simpa [hn] using eq.symm

theorem cascade (h : Has r i 137 (patch x y c)) :
    run r 85 (i+104) = nand x y ∧ run r 101 (i+101) = nand (nand x y) c := by
  have mid := first h
  constructor
  · have bit := mid 19 (by decide)
    rw [(literal _ _ _).1,show i+85+↑(19:Nat)=i+104 by omega] at bit
    exact bit.symm
  · have out := second mid
    rw [← run_add,show i+85+16=i+101 by omega] at out
    exact out

end Rule30.TileCascade
