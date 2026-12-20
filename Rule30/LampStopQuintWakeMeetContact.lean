import Rule30.LampStopQuintWakeMeetPrepare
import Rule30.LampStopQuintWakeMeetCheck

/-!
The prepared cells reach the live register, replacing only the
agreed incoming. Unroll the finite certificate, then hand off to
indefinitely many subsequent reads without any boundary assumption
on the rest of the eastern half-line.
-/
namespace Rule30.LampStop.Quint.Wake.Meet
open Grid.Revisit.ClockRail
open HiddenTile (Strip)
open Ruler (frame)
open HiddenTile.Restart (under realized)
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000

variable {x y : Row} {b c : Bool} {i : Index} {m t r : Nat} {j : Int}

variable {v w n : Nat} {d e : Bool}

def target (v : Nat) : Row := fun z =>
  if z< -60 then stock 0 z else (full v false false).testBit (z+60).toNat
def load (m v : Nat) (x : Row) := plan x (date m) (target v)

theorem agree (b c : Bool) (k : Nat) (l : k<65) :
    (full v false false).testBit k=(full v b c).testBit k := by
  have z : ∀u d,∀k : Fin 65,(add (mark false false)).testBit k.val=
      (add (mark u d)).testBit k.val := by decide +kernel
  simp only [full,Nat.testBit_xor,Nat.testBit_mod_two_pow,
    decide_eq_true (show k<320 by omega),Bool.true_and,z b c ⟨k,l⟩]

theorem unchanged (h : v<2^28) (b c : Bool) (l : 65≤n) (u : n<320) :
    (full v b c).testBit n=(mark b c).testBit (n-60) := by
  have q : (v <<< 37)<2^65 := by rw [Nat.shiftLeft_eq];omega
  have a : (v <<< 37).testBit n=false := by
    conv => lhs;lhs;rw [← Nat.mod_eq_of_lt q]
    rw [Nat.testBit_mod_two_pow,decide_eq_false (by omega)];rfl
  simp only [full,Nat.testBit_xor,Nat.testBit_mod_two_pow,decide_eq_true u,Bool.true_and,
    a,Bool.xor_false,add_bits,if_neg (show ¬n<60 by omega)]

theorem incoming (h : Live x 0 b i) :
    Known x 0 260 (mark b (lo i)) := by
  have q : ∀u j,260≤size u j ∧ ∀n : Fin 260,
      (word u j).testBit n.val=(mark u (lo j)).testBit n.val := by decide +kernel
  intro n l
  rw [h.2 n (by have := (q b i).1;omega)]
  exact (q b i).2 ⟨n,l⟩

theorem contact (h : Live x (start m) b i) (z : v<2^28) :
    Patch (run (load m v x) (date m)) (-60) 320 (full v b (lo i)) := by
  rw [load,separate h.pair]
  constructor
  · intro k j l
    dsimp only
    rw [if_pos (by omega),target,if_pos (by omega),stock]
    congr 1;omega
  have f := incoming (atVisit h)
  rw [low] at f
  intro k l
  dsimp only
  by_cases a : k<65
  · rw [if_pos (by omega),target,if_neg (by omega),
      show (-60+↑k+60:Int).toNat=k by omega,agree _ _ _ a]
  rw [if_neg (by omega),unchanged z _ _ (by omega) l,
    show (-60+↑k:Int)=0+↑(k-60:Nat) by omega,f _ (by omega)]

theorem rise (h : Patch x j (60+n) (add w)) : Patch x (j+60) n w := by
  obtain ⟨z,e⟩ := split_left h.2
  refine ⟨?_,e⟩
  intro k
  cases k with
  | zero => rwa [show j+60-60*(↑(0:Nat)+1)=j by omega]
  | succ k =>
    rw [show j+60-60*(↑(k+1:Nat)+1)=j-60*(↑k+1) by omega]
    exact h.1 k

theorem execute (h : Live x (start m) b i) (z : v<2^28) (w : works v b (lo i) d e) :
    Pair (run (load m v x) (date m+1440)) (-480) d e := by
  have a := rise ((contact h z).travel w)
  rwa [show 90*16=1440 by rfl,show -60-(30:Int)*↑(16:Nat)+60= -480 by omega,←run_add] at a

end Rule30.LampStop.Quint.Wake.Meet
