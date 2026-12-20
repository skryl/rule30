import Rule30.GridRevisitPhaseForkWakeSubtractHoldEpochSwitchLoad

/-!
A chain of identity relays lengthens the approach to the register.
The conditional READ marker is absent in every full idle window,
including windows spanning two relays or the final plate joint.
All offsets are ordinary Rule 30 cells in increasing spatial order.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Shield
open HiddenFollow.Phase HiddenTile
open Ruler (frame)
open LampStop.Borrow.Toggle (Probe.marker)
open LampStop.Borrow.Toggle
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 7000
set_option exponentiation.threshold 4096

def joined (p : Nat) := 2^27*Tile.rest.slab p+(slab false (p+24) >>> 3234)

theorem same_edge : ∀p : Fin 34,
    Tile.rest.slab p.val >>> 219 = slab false p.val >>> 3234 := by decide +kernel

open Plan.Packed (ones ones_bit)

-- A set bit records a starting position where at least one
-- required marker cell disagrees. One shift checks every start.
def misses (a n : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => misses a n k ||| ((a >>> k) ^^^ (if Probe.marker.testBit k then ones n else 0))

def free (a n : Nat) := (misses a n 28 &&& ones n) == ones n

theorem excludes {a n i : Nat} (h : free a n=true) (l : i<n) :
    (a >>> i)%2^28≠Probe.marker := by
  intro bad
  have q (k : Nat) (p : k≤28) : (misses a n k).testBit i=false := by
    induction k with
    | zero => simp [misses]
    | succ k ih =>
      have t := congrArg (fun v : Nat => v.testBit k) bad
      dsimp only at t
      rw [Nat.testBit_mod_two_pow,decide_eq_true (by omega : k<28),Bool.true_and,
        Nat.testBit_shiftRight,Nat.add_comm i k] at t
      rw [misses,Nat.testBit_or,ih (by omega),Bool.false_or,Nat.testBit_xor,
        Nat.testBit_shiftRight,t]
      cases Probe.marker.testBit k <;> simp [l]
  have z := congrArg (fun v : Nat => v.testBit i) (beq_iff_eq.mp h)
  dsimp only at z
  rw [Nat.testBit_and,q _ (by omega),ones_bit,decide_eq_true l] at z
  contradiction

theorem joints : ∀p : Fin 34, free (joined p.val) 246=true := by decide +kernel

theorem approach : ∀p : Fin 34, free (slab false p.val >>> 2363) 871=true := by
  decide +kernel

variable {x : Row} {i j : Int} {p n a : Nat}

def Match (x : Row) (i : Int) := Strip x i 28 Probe.marker

theorem window (h : Strip x j n a) (l : j≤i) (r : i+28≤j+↑n) (m : Match x i) :
    (a >>> (i-j).toNat)%2^28=Probe.marker := by
  have sz : Probe.marker%2^28=Probe.marker := by decide
  conv => rhs;rw [←sz]
  apply Nat.eq_of_testBit_eq
  intro u
  rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
  by_cases z : u<28
  · rw [Nat.testBit_shiftRight,←h _ (by omega),←m _ z,
      show j+↑((i-j).toNat+u)=i+↑u by omega]
  simp [z]

def Edge (x : Row) (j : Int) (p : Nat) :=
  Strip x (j-27) 27 (slab false p >>> 3234)

theorem plateEdge (h : Plate x j p false) : Edge x j p := by
  intro i l
  rw [Nat.testBit_shiftRight,show j-27+↑i=j-3261+↑(3234+i:Nat) by omega]
  exact h (3234+i) (by change 3234+i<3261;omega)

theorem restEdge (h : Strip x (j-246) 246 (Tile.rest.slab p)) : Edge x j p := by
  have u : Tile.rest.slab p >>> 219 = slab false p >>> 3234 := by
    simpa only [Tile.slab,slab,Nat.mod_mod] using same_edge ⟨p%34,by omega⟩
  intro i l
  rw [←u,Nat.testBit_shiftRight,show j-27+↑i=j-246+↑(219+i:Nat) by omega]
  exact h (219+i) (by omega)

theorem plateQuiet (h : Plate x j p false) (l : j-898≤i) (r : i+28≤j) :
    ¬Match x i := by
  intro m
  have b : Strip x (j-3261) 3261 (slab false p) := h
  have w := window b (by omega) (by omega) m
  apply excludes (i:=(i-j+898).toNat) (approach ⟨p%34,by omega⟩) (by omega)
  simpa only [←Nat.shiftRight_add,slab,Nat.mod_mod,show 2363+(i-j+898).toNat=(i-(j-3261)).toNat by omega] using w

theorem restQuiet (h : Strip x (j-246) 246 (Tile.rest.slab p))
    (q : Edge x (j-246) (p+24)) (l : j-246<i+28) (r : i+28≤j) :
    ¬Match x i := by
  have z : Strip x (j-246-27) (27+246) (joined p) := by
    apply Pace.join q
    · exact h
    have e : slab false (p+24)<2^3261 := (parts false (p+24)).1
    rw [Nat.shiftRight_eq_div_pow]
    exact (Nat.div_lt_iff_lt_mul (by decide)).mpr (by rw [show 2^27*2^3234=(2:Nat)^3261 by decide];exact e)
  intro m
  have w := window z (by omega) (by omega) m
  apply excludes (i:=(i-(j-246-27)).toNat) (joints ⟨p%34,by omega⟩) (by omega)
  simpa only [joined,Tile.slab,slab,Nat.mod_mod,show (p%34+24)%34=(p+24)%34 by omega] using w

end Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Shield
