import Rule30.DoubleRelayBobbinTrackPulseCountEdit

/-! Certify the full aperture through any requested tick using
only the control history strictly before that tick. -/
namespace Rule30.DoubleRelay.Bobbin.Track.PulseGap.Count
open Packet Rule30.Plan.Packed
open Slot (Pair Stock)
set_option Elab.async false

def advanceAt (q : Pair) (i v : Nat) := update 1 (join 1 1 (signal q i).toNat v)
def alter (k : Nat) (o : Option Bool) (v : Nat) :=
  match o with
  | none => v
  | some b => if v.testBit k=b then v else v ^^^ 2^k

def patched (e : Edit) (v : Nat) := alter 2 e.1 (alter 3 e.2 v)

def coil (q : Pair) (e : Edit) : Nat → Nat
  | 0 => seed
  | i+1 => patched (localChange e i) (advanceAt q i (coil q e i))

variable {w : Stock} {n m v i : Nat} {x : Row} {q : Pair}

theorem written (h : Has x 1 n v) (k : Nat) (e : Option Bool) :
    Has (put k e x) 1 n (alter k e v) := by
  cases e with
  | none => exact h
  | some b =>
    intro i l
    rw [put,alter]
    dsimp only
    by_cases a : i=k
    · subst i
      rw [if_pos (by omega : (1:Int)+k=k+1)]
      split
      · assumption
      · rename_i f
        rw [Nat.testBit_xor,Nat.testBit_two_pow]
        cases p : v.testBit k <;> cases b <;> simp_all
    rw [if_neg (by omega : (1:Int)+i≠k+1)]
    split
    · exact h i l
    rw [Nat.testBit_xor,Nat.testBit_two_pow]
    simpa [a,Ne.symm a] using h i l

theorem tick (g : Has x 1 n v) (e : x 0=signal q i) :
    Has (step x) 1 (n-1) (advanceAt q i v) := by
  by_cases a : n=0
  · intro k l
    omega
  have z : Has x 0 1 (signal q i).toNat := by
    intro k l
    rw [show k=0 by omega,Int.natCast_zero,Int.zero_add,e]
    cases signal q i <;> rfl
  exact (z.append g).after 1 (by omega)

variable (f : Edits) (a : w n=some q)
include a

theorem known (i : Nat) (l : i≤99) (h : (plan w).History (trace w x f) (start n+i)) :
    Has (trace w x f (start n+i)) 1 (100-i) (coil q (f n) i) := by
  induction i with
  | zero =>
    apply fresh
    refine ⟨by unfold start;omega,?_⟩
    intro s p b
    have r : 560*n+10≤s := by unfold start at *;omega
    have d : (s+1)%560≠506 := by unfold start at *;omega
    have z : (s+1)%560≠535 := by unfold start at *;omega
    exact ⟨(h s b).trans (quiet w n r b),
      funext fun i => away _ _ _ s i (Or.inr d) (Or.inr z)⟩
  | succ i ih =>
    have z := (h (start n+i) (by omega)).trans (clock a (by omega))
    have y := tick (ih (by omega) (fun k g => h _ (by omega))) z
    rw [←Nat.add_assoc,trace,inside a _ (by omega),coil,show 100-(i+1)=100-i-1 by omega]
    exact written (written y _ _) _ _

end Rule30.DoubleRelay.Bobbin.Track.PulseGap.Count
