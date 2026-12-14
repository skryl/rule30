import Rule30.NorRead

/-!
On the single-site orbit every sufficiently far left address j is
the output of four useful NOR gates. We can prescribe the bit and
also the parity of the times when that bit can affect site j−1.
The second choice lets us leave a later gate marker undisturbed.
-/
namespace Rule30.NorSweep
open Counter Pulse Clock Carrier Plan.Packed

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

/-- Parity of the ticks where site j+1 is low. A difference at j
toggles the difference at j−1 exactly on those ticks. -/
def parity (j : Int) (s : Nat) : Nat → Bool
  | 0 => false
  | n+1 => parity j s n ^^ !cell one (s+n) (j+1)

private def bitAt (p s k d : Nat) := read (s+k) (p+2*k+d)

private def grade (p s : Nat) : Nat → Bool
  | 0 => false
  | n+1 => grade p s n ^^ !bitAt p s n 1

private theorem loop : Returns one 115 168 8 := by
  have check : orbit (168+8) &&& ones 116 = orbit 168 &&& ones 116 := by decide +kernel
  intro i hi
  by_cases neg : i < 0
  · rw [(root.after _).blank i neg,(root.after _).blank i neg]
  have eq := congrArg (fun n => n.testBit i.toNat) check
  simp only [Nat.testBit_and,ones_bit,decide_eq_true (show i.toNat < 116 by omega),
    Bool.and_true] at eq
  change read _ _ = read _ _ at eq
  rwa [read_eq,read_eq,Int.toNat_of_nonneg (by omega)] at eq

private def witness (p r : Nat) (z h : Bool) :=
  ([0, 6, 3, 2, 0, 11, 44, 6, 0, 13, 7, 2, 0, 10, 29, 5, 0, 6, 3, 2, 0, 11, 53, 6, 0, 13, 7, 2, 0, 10, 30, 5, 18, 4, 6, 0, 18, 2, 4, 20, 18, 52, 37, 0, 4, 2, 11, 10, 28, 4, 6, 0, 30, 2, 4, 32, 20, 15, 24, 0, 4, 2, 11, 10][32*p+4*r+2*z.toNat+h.toNat]?).getD 0

private theorem table (p : Fin 2) (r : Fin 8) (z h : Bool) :
    let k := witness p r z h
    k ≤ 55 ∧ bitAt p (168+r.val) k 0 = true ∧
      bitAt p (168+r.val) k 1 = !z ∧ bitAt p (168+r.val) k 2 = false ∧
      grade p (168+r.val) (k+1) = h := by
  decide +revert +kernel

private theorem hit {p s : Nat} (hp : p ≤ 1) (hs : 168 ≤ s)
    {k d : Nat} (hk : k ≤ 55) (hd : d ≤ 2) :
    bitAt p (168+s%8) k d = cell one (s+k) (address p s + d) := by
  rw [bitAt, read_eq, cell, ray, ← show (p:Int)+2*k+d-↑(s+k:Nat) =
    address p s + ↑d + ↑(s+k:Nat) by unfold address;omega]
  change _ = ray one (s+k) _
  have same := (loop.times (s/8-21)).later
    (show 168 ≤ 168+s%8+k by omega) (p+2*k+d) (by omega)
  rw [show 168+s%8+k+8*(s/8-21) = s+k by omega] at same
  exact same.symm

/-- Both an actual 1→0 rewrite and a 1→1 write exist for either
transport parity. The actual writer has inputs !z and 0. -/
theorem source {p s : Nat} (hp : p ≤ 1) (hs : 168 ≤ s) (z h : Bool) :
    ∃ k ≤ 55, Gate (cell one (s+k)) (address p s+1) (!z) false ∧
      cell one (s+k+1) (address p s) = z ∧ parity (address p s) s (k+1) = h := by
  let k := witness p (s%8) z h
  obtain ⟨le,a,b,c,e⟩ := table ⟨p,by omega⟩ ⟨s%8,by omega⟩ z h
  dsimp only at *
  change k ≤ 55 at le
  rw [hit hp hs le (by decide),Int.ofNat_zero,Int.add_zero] at a
  rw [hit hp hs le (by decide),Int.ofNat_one] at b
  rw [hit hp hs le (by decide)] at c
  have g : Gate (cell one (s+k)) (address p s+1) (!z) false :=
    ⟨by simpa using a,b,by rwa [show address p s+1+1=address p s+↑(2:Nat) by omega]⟩
  refine ⟨k,le,g,?_,?_⟩
  · have r := g.result
    rw [← Writeback.step_rows,Int.add_sub_cancel] at r
    simpa [nor] using r
  have eq (m : Nat) (hm : m ≤ 56) :
      grade p (168+s%8) m = parity (address p s) s m := by
    induction m with
    | zero => rfl
    | succ m ih => rw [grade,parity,ih (by omega),hit hp hs (by omega) (by decide),Int.ofNat_one]
  exact (eq _ (by omega)).symm.trans e

end Rule30.NorSweep
