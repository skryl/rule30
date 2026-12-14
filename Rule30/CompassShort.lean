import Rule30.CompassWriteEnd

/-!
A second finite compiler needs no padding. A translated count of
one on the left leaves the detector silent forever. Its placement
also fixes the background phase for every program length.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Port.Wake.Write
open Ruler

def offset (n : Nat) : Int := -240-(26340*n-240)%101

theorem offsets (n : Nat) : -340≤offset n ∧ offset n≤ -240 ∧
    (offset n+26340*n)%101=0 := by unfold offset; omega

def finish (n i : Nat) :=
  let j := -1-i-offset n
  if j<0 then stock 0 j else input 0 j

def short (p : Program) (n w : Nat) := start (build p (finish n) 0 n) w

theorem short_active (p : Program) (w : Nat) {i n : Nat} (lt : i<n) :
    At p w i (short p n w) := finite p _ w lt

theorem stopped (p : Program) (n w : Nat) :
    End (shift (epoch (short p n w) n) (offset n)) := by
  have h := (runFinite p (finish n) n w n (Nat.le_refl _)).1
  rw [Nat.sub_self,build] at h
  let x := shift (epoch (short p n w) n) (offset n)
  have e (j : Int) (lo : j<202) :
      x j=if j<0 then stock 0 j else input 0 j := by
    have q := h.2 (-1-j-offset n).toNat
    have r := offsets n
    rw [finish,show (-1:Int)-↑(-1-j-offset n).toNat=j+offset n by omega,
      Int.add_sub_cancel] at q
    exact q
  refine ⟨(prepared (fun i => x (202+i))).1.copy ?_,fun i => ?_⟩
  · intro j lo
    change x j=_
    by_cases hi : j<202
    · rw [e j hi,if_neg (by omega),input,seed,seed,if_pos hi,if_pos hi]
    rw [seed,if_neg hi,show (202:Int)+↑(j-202).toNat=j by omega]
  exact (e _ (by omega : (-1:Int)-i<202)).trans (if_pos (by omega))

theorem short_left (p : Program) (n w : Nat) (j : Int)
    (lo : j< -340-65850*n) : short p n w j=stock 0 j := by
  apply recover_left _ (2634*n) (offset n-↑(2634*n:Nat)) _ _ (by have := offsets n;omega)
  intro k hk
  have a := (stopped p n w).plain (k+↑(2634*n:Nat)-offset n) (by omega)
  rw [shift,Int.sub_add_cancel] at a
  rw [frame,←epoch,a,stock,stock]
  apply bit.same
  have := offsets n
  omega

theorem short_right (p : Program) (n w : Nat) (j : Int) (hi : w.log2+203≤j) :
    short p n w j=false := by
  rw [short,start,if_neg (by omega),input,seed,if_neg (by omega)]
  exact Watched.short w _ (by omega)

theorem short_prefix (p : Program) (n w : Nat) (j : Int)
    (lo : -↑(2634*n:Nat)≤j) : short p n w j=compile p n w j := by
  rw [short,compile,row,start,start]
  split
  · exact build_same (bounds n).1 (fun k hk => by simp [padded,hk]) _ (by omega)
  rfl

theorem terminated (p : Program) (n w t : Nat) (j : Int) (lo : j< -340) :
    run (epoch (short p n w) n) t j=stock t (j-offset n-t) := by
  have h := (stopped p n w).early t (j-offset n) (by have := offsets n;omega)
  rwa [displaced,Int.sub_add_cancel] at h

theorem silent (p : Program) (n w t : Nat) :
    ¬detector.fires (run (epoch (short p n w) n) t) := by
  intro h
  have v := (fires.mp h).1
  have e := v 1 (by decide)
  have f := v 102 (by decide)
  rw [terminated _ _ _ _ _ (by decide),stock] at e f
  apply (show signature.testBit 1≠signature.testBit 102 by decide +kernel)
  rw [←e,←f]
  apply bit.same
  omega

end Rule30.Rotor.Front.Pair.Compass.Port.Wake.Write
