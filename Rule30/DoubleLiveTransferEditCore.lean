import Rule30.DoubleLiveTransferFree
import Rule30.DoubleBase

/-!
Finite cones for a one-cell intervention at the decrement sensor.
All trajectories in this module use ordinary Rule 30 after the edit.
The right exterior is arbitrary even for the 130-tick cone, which
extends nine sites beyond zero.
-/
namespace Rule30.Two.Transfer
open Double.Live
open Double (power power_sweep)
open Rotor.Front.Pair.Compass.Switch (Strip)

def flip (x : Row) : Row := fun k => x k ^^ decide (k= -121)

theorem flipped (x : Row) : Rightmost (flip x) x (-121) := by
  constructor
  · rw [flip,decide_eq_true rfl]
    cases x (-121) <;> decide
  intro k l
  rw [flip,decide_eq_false (by omega),Bool.xor_false]

variable {x y : Row} {b c : Train}

private theorem same (hx : Fits x b c) (hy : Fits y b c)
    (t : Nat) (j : Int) (a : j≤0) (l : j+↑t≤120) :
    run (flip x) t j=run (flip y) t j := by
  induction t generalizing j with
  | zero =>
    obtain ⟨u,rfl⟩ : ∃ u : Nat, j= -↑u := ⟨(-j).toNat,by omega⟩
    rw [run,run,flip,flip,hx,hy]
  | succ t ih =>
    by_cases e : j=0
    · subst j
      rw [((flipped x).after (t+1)).2 _ (by omega),
        ((flipped y).after (t+1)).2 _ (by omega),hx.emit,hy.emit]
    rw [run,run,Rule30.step,Rule30.step,ih _ (by omega) (by omega),
      ih _ (by omega) (by omega),ih _ (by omega) (by omega)]

private def ref (f : Train) : Row := fun j =>
  if j≤0 then west f (-j).toNat 0 else false

private def patch (f : Train) (r : Nat) := Watched.pack (pack f r) ^^^ 2^(r-121)

private theorem strip (f : Train) (r : Nat) (l : 121≤r) :
    Strip (flip (ref f)) (-↑r) (patch f r) := by
  intro i
  rw [flip,patch,Nat.testBit_xor,Nat.testBit_two_pow,Watched.pack_bit,
    ref,pack_eq]
  simp only [show -↑r+(↑i:Int)= -121 ↔ r-121=i by omega]
  by_cases z : i≤r
  · rw [if_pos (by omega),List.getElem?_eq_getElem (by rw [List.length_ofFn];omega)]
    simp only [List.getElem_ofFn,Option.getD_some,show (-(-↑r+(↑i:Int))).toNat=r-i by omega]
  rw [if_neg (by omega),List.getElem?_eq_none (by rw [List.length_ofFn];omega)]
  rfl

def image (f : Train) (r t k : Nat) :=
  (power t (patch f r)).testBit (r-k-t)

private theorem image_congr {f g : Train} {r : Nat} (e : ∀ i≤r, f i=g i)
    (t k : Nat) : image f r t k=image g r t k := by
  have h : pack f r=pack g r := by
    rw [pack_eq,pack_eq]
    congr 1
    funext i
    apply west_congr
    intro j u
    rw [Nat.zero_add]
    exact e j (by omega)
  rw [image,image,patch,patch,h]

theorem echo (h : Fits x b c) (d t k r : Nat) (l : 121≤r)
    (a : k+t≤r) (u : t≤k ∨ (d=0 ∧ t≤k+120)) (f : Train)
    (e : ∀ i≤r, level b c (d+i)=f i) :
    run (flip (run x d)) t (-↑k)=image f r t k := by
  let g := fun i => level b c (d+i)
  have z : run (flip (run x d)) t (-↑k)=run (flip (ref g)) t (-↑k) := by
    rcases u with p|⟨rfl,p⟩
    · apply light_cone
      intro j lo hi
      obtain ⟨n,rfl⟩ : ∃ n : Nat, j= -↑n := ⟨(-j).toNat,by omega⟩
      rw [flip,flip,h.west_at,ref,if_pos (by omega),
        show (- -(↑n:Int)).toNat=n by omega]
      congr 1
      apply west_congr
      intro i _
      rw [Nat.zero_add]
    have eq : ref g=seed b c 0 := by
      funext j
      simp [ref,g,seed]
    rw [run,eq]
    exact same h (fits_seed _ _ _) t _ (by omega) (by omega)
  have v := (strip g r l).after t (r-k-t)
  change run (flip (ref g)) t (-↑r+↑(r-k-t:Nat)+↑t)=_ at v
  rw [show -↑r+↑(r-k-t:Nat)+(↑t:Int)= -↑k by omega,← power_sweep] at v
  exact z.trans (v.trans (image_congr (f:=g) e t k))

end Rule30.Two.Transfer
