import Rule30.Plan.Planes
import Rule30.Plan.Pass

/-!
An obstruction for the two-bit pilot. Coordinates start at the first data
slot. The entire header and left background are arbitrary but shared.
The right background is also arbitrary, anchored just after the end block.
No periodicity, header recognition, or halt detector is assumed.
-/
namespace Rule30.Plan.TwoBit
open Planes

abbrev Pair := Bool × Bool
def bits (x : Pair) := [x.1,x.2]

def distinct (z o e g : Pair) :=
  z ≠ o ∧ z ≠ e ∧ z ≠ g ∧ o ≠ e ∧ o ≠ g ∧ e ≠ g

def plant (l r : Row) (data : List Bool) : Row := fun j =>
  if j < 0 then l j
  else if h : j.toNat < data.length then data[j.toNat]
  else r (j - data.length)

/-- Necessary suffixes only. Each one-bit input checks the full two-slot
output plus end. For two input bits, check just the last two slots and end.
The second bit is processed in phase one, so a one there produces 01. -/
def Passes (tau : Nat) (l r : Row) (z o e g : Pair) : Prop :=
  let Z := bits z
  let O := bits o
  let E := bits e
  let G := bits g
  let short := fun x => slice (run (plant l r x) (tau+2)) 0 6
  let long := fun x => slice (run (plant l r x) (2*tau+2)) 4 6
  short (Z++E) = G++G++E ∧ short (O++E) = O++Z++E ∧
  long (Z++Z++E) = G++G++E ∧ long (Z++O++E) = Z++O++E ∧
  long (O++Z++E) = G++G++E ∧ long (O++O++E) = Z++O++E

private theorem slice_add (x : Row) (j : Int) (a b : Nat) :
    slice x j (a+b) = slice x j a ++ slice x (j+a) b := by
  induction a generalizing j with
  | zero => simp [slice]
  | succ a ih =>
    rw [Nat.succ_add, slice, slice, ih, List.cons_append,
        show j+1+a = j+↑(a+1) by omega]

private theorem plant_slice (l r : Row) (d : List Bool) (a b : Nat) :
    slice (plant l r d) (-↑a) (a+d.length+b) =
      slice l (-↑a) a ++ d ++ slice r 0 b := by
  rw [Nat.add_assoc, slice_add, show -↑a + ↑a = (0:Int) by omega, slice_add, Int.zero_add, List.append_assoc]
  congr 1
  · apply List.ext_getElem
    · simp
    · intro k hk hk'
      rw [get_slice, get_slice, plant, if_pos (by simp at hk; omega)]
  congr 1
  · apply List.ext_getElem
    · simp
    · intro k hk hk'
      rw [get_slice, plant, if_neg (by omega), dif_pos (by omega)]
      simp
  · apply List.ext_getElem
    · simp
    · intro k hk hk'
      rw [get_slice, get_slice, plant, if_neg (by omega), dif_neg (by omega)]
      congr 1
      omega

/-- Each lane fixes the shared left and right cells needed for the short
inputs and the extra cells to their left needed for the long inputs.
The additional right cells in the long cones admit either value. -/
private def check (tau : Nat) (z o e g : Pair) : Nat :=
  let a := 2*tau-2
  let b := tau+4
  let m := mask (a+b)
  let lt := (table (a+b)).take a
  let rt := (table (a+b)).drop a
  let short := fun (x : List Bool) (y : List Bool) =>
    agrees m (ev (lt.drop (a-(tau+2)) ++ x.map (fixed m) ++ rt) (tau+2)) y
  let long := fun (x : List Bool) (y : List Bool) =>
    agrees m (ev (lt ++ x.map (fixed m) ++ rt ++ List.replicate (tau+2) ⟨m,m⟩) (2*tau+2)) y
  let Z := bits z
  let O := bits o
  let E := bits e
  let G := bits g
  let gg := G++G++E
  let zo := Z++O++E
  short (Z++E) gg &&& short (O++E) (O++Z++E) &&&
  long (Z++Z++E) gg &&& long (Z++O++E) zo &&& long (O++Z++E) gg &&& long (O++O++E) zo

private theorem check_sound {tau : Nat} (ht : 4 ≤ tau) {l r : Row} {z o e g : Pair}
    (ok : Passes tau l r z o e g) : check tau z o e g ≠ 0 := by
  let a := 2*tau-2
  let b := tau+4
  let m := mask (a+b)
  let lt := (table (a+b)).take a
  let rt := (table (a+b)).drop a
  obtain ⟨i, hi, all⟩ := exhaustive (slice l (-↑a) a ++ slice r 0 b)
  simp only [List.length_append, length_slice] at hi all
  have hm : m.testBit i = true := mask_bit hi
  have hl : Covers i lt (slice l (-↑a) a) := by
    simpa only [List.take_append_of_le_length (show a ≤ (slice l (-↑a) a).length by simp),
      List.take_of_length_le (show (slice l (-↑a) a).length ≤ a by simp)] using all.take a
  have hr : Covers i rt (slice r 0 b) := by
    simpa only [List.drop_append_of_le_length (show a ≤ (slice l (-↑a) a).length by simp),
      List.drop_eq_nil_of_le (show (slice l (-↑a) a).length ≤ a by simp), List.nil_append]
      using all.drop a
  have short (x y : List Bool) (hx : x.length = 4)
      (hy : slice (run (plant l r x) (tau+2)) 0 6 = y) :
      (agrees m (ev (lt.drop (a-(tau+2)) ++ x.map (fixed m) ++ rt) (tau+2)) y).testBit i = true := by
    have left := hl.drop (a-(tau+2))
    rw [slice_drop, show -↑a + ↑(a-(tau+2)) = -(↑(tau+2) : Int) by unfold a; omega,
      show a-(a-(tau+2)) = tau+2 by unfold a; omega] at left
    have init := (left.append (covers_fixed hm x)).append hr
    rw [← plant_slice, show tau+2+x.length+b = 6+2*(tau+2) by unfold b; omega] at init
    have out := ev_sound (tau+2) init
    rw [show -↑(tau+2) + ↑(tau+2) = (0:Int) by omega, hy] at out
    exact agrees_sound out hm
  have long (x y : List Bool) (hx : x.length = 6)
      (hy : slice (run (plant l r x) (2*tau+2)) 4 6 = y) :
      (agrees m (ev (lt ++ x.map (fixed m) ++ rt ++ List.replicate (tau+2) ⟨m,m⟩)
        (2*tau+2)) y).testBit i = true := by
    have extra := covers_free hm (slice r b (tau+2))
    rw [length_slice] at extra
    have init := ((hl.append (covers_fixed hm x)).append hr).append extra
    have eq : slice r 0 (b+(tau+2)) = slice r 0 b ++ slice r b (tau+2) := by
      rw [slice_add, Int.zero_add]
    rw [List.append_assoc _ (slice r 0 b), ← eq, ← plant_slice,
      show a+x.length+(b+(tau+2)) = 6+2*(2*tau+2) by unfold a b; omega] at init
    have out := ev_sound (2*tau+2) init
    rw [show -↑a + ↑(2*tau+2) = (4:Int) by unfold a; omega, hy] at out
    exact agrees_sound out hm
  obtain ⟨q0,q1,q00,q01,q10,q11⟩ := ok
  have hit : (check tau z o e g).testBit i = true := by
    simp only [check, Nat.testBit_and, Bool.and_eq_true]
    exact ⟨⟨⟨⟨⟨short _ _ rfl q0, short _ _ rfl q1⟩, long _ _ rfl q00⟩,
      long _ _ rfl q01⟩, long _ _ rfl q10⟩, long _ _ rfl q11⟩
  intro h
  simp [h] at hit

-- Splitting by the three input blocks keeps memory bounded during reduction.
set_option maxHeartbeats 20000000 in
private theorem checked {tau : Nat} (clock : tau = 4 ∨ tau = 6)
    (z o e g : Pair) (h : distinct z o e g) : check tau z o e g = 0 := by
  unfold distinct at h
  rcases z with ⟨a,b⟩
  rcases o with ⟨c,d⟩
  rcases e with ⟨p,q⟩
  rcases g with ⟨u,v⟩
  rcases clock with rfl | rfl
  · decide +revert +kernel
  · cases a <;> cases b <;> cases c <;> cases d <;> cases p <;> cases q <;>
      decide +revert +kernel

/-- With either proposed clock, even the suffixes fail. -/
theorem impossible {tau : Nat} (clock : tau = 4 ∨ tau = 6)
    (l r : Row) (z o e g : Pair) (h : distinct z o e g) : ¬ Passes tau l r z o e g :=
  fun pass => check_sound (by omega) pass (checked clock z o e g h)

end Rule30.Plan.TwoBit
