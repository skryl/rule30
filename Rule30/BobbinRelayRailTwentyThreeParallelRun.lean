import Rule30.BobbinRelayRailTwentyThreeParallel

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
One common selector installs either the intact clock or the
explicit period-two converter. The observation date depends only
on the delay setting and maximum tile index. All positions in the
selected prefix are synchronized on the same unmodified orbit.
-/

def install (k : Nat) (s : Bool) (a b : Data) : Row := fun j =>
  if j<0 then stock a b j
  else if s then Reset.patch k (fun _ => false) 1281 j
  else board 0 (fun _ => false) j

def bound (k n : Nat) := 28*k+34*n+54
def stamp (k n : Nat) := 46*jump (bound k n)

theorem off (k : Nat) (a b : Data) : install k false a b=stock a b := by
  funext j
  rw [install]
  by_cases h : j<0
  · rw [if_pos h]
  rw [if_neg h,stock,if_neg h];rfl

theorem unchanged (k : Nat) (a b : Data) (j : Int) (l : j<Reset.cut k) :
    install k true a b j=stock a b j := by
  rw [install]
  by_cases h : j<0
  · rw [if_pos h]
  rw [if_neg h,if_pos rfl,Reset.common k _ _ _ l,stock,if_neg h]

theorem boundary (k : Nat) (a b : Data) (t : Nat) :
    frame (install k true a b) t (Reset.cut k)=decide (t%2=0) ∧
    frame (install k true a b) t (Reset.cut k+1)=decide (t%2=1) := by
  have h : ∀ j≥Reset.cut k,install k true a b j=Reset.patch k (fun _ => false) 1281 j := by
    intro j l
    rw [install,if_neg (by unfold Reset.cut Reset.east at l;omega),if_pos rfl]
  have y := Ruler.same h t
  rw [y _ (by omega),y _ (by omega)]
  exact Reset.boundary k _ _

variable {i j t n : Nat}

theorem period (k : Nat) (a b : Data) (h : i≤n) (l : j<372) (t m : Nat) :
    frame (install k true a b) (t+ArrayBit.period (bound k n)*m) (lane i j)=
      frame (install k true a b) t (lane i j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ,←Nat.add_assoc]
    refine Eq.trans ?_ ih
    have g := Reset.spread _ (boundary k a b) (11*bound k n-1) (lane i j)
      (by unfold lane bound Reset.cut Reset.east;omega)
      (by unfold lane Reset.cut Reset.east;omega)
    rw [Nat.sub_add_cancel (by unfold bound;omega : 1≤11*bound k n)] at g
    have w := g (t+ArrayBit.period (bound k n)*m)
    unfold RayPeriod.ray at w
    unfold ArrayBit.period at w ⊢
    exact w

theorem sample (k : Nat) (s : Bool) (a b : Data) (h : i≤n) (u : j<372) (l : t≤21) :
    frame (install k s a b) (stamp k n+t) (lane i j)=
      (work (a i) (b i) (t+2*s.toNat)).testBit j := by
  cases s with
  | false =>
    rw [off,stamp,Bool.toNat_false,Nat.mul_zero,Nat.add_zero]
    exact read a b _ i j t u (by omega)
  | true =>
    rw [Bool.toNat_true,Nat.mul_one,
      show stamp k n+t=t+2+ArrayBit.period (bound k n)*44 by
        have g := jump_eq (bound k n);unfold stamp;omega,
      period k a b h u (t+2) 44]
    have q : frame (install k true a b) (t+2) (lane i j)=
        frame (stock a b) (t+2) (lane i j) := by
      apply light_cone
      intro z _ w
      exact unchanged k a b z (by unfold lane at w;unfold Reset.cut Reset.east;omega)
    rw [q]
    simpa only [Nat.mul_zero,Nat.zero_add] using read a b 0 i j (t+2) u (by omega)

theorem later (k n : Nat) : stamp k n+21<stamp k (n+1) := by
  have a := jump_eq (bound k n)
  have b := jump_eq (bound k (n+1))
  have z : ArrayBit.period (bound k n)<ArrayBit.period (bound k (n+1)) := by
    unfold ArrayBit.period
    exact Nat.pow_lt_pow_of_lt (by decide) (by unfold bound;omega)
  unfold stamp;omega

theorem exterior (k : Nat) (s : Bool) (x y : List Bool) :
    (∀z≥Reset.east k,install k s (store x) (store y) z=board 0 (fun _ => false) z) ∧
    ∀z : Int,z< -372*(↑(max x.length y.length):Int) →
      install k s (store x) (store y) z=board 0 (fun _ => false) z := by
  constructor
  · intro z h
    rw [install,if_neg (by unfold Reset.east at h;omega)]
    split
    · exact Reset.outside k _ _ (by decide) _ (by unfold Reset.east at h;omega)
    rfl
  intro z h
  have u : z<0 := by omega
  rw [install,if_pos u,stock,if_pos u,board,if_neg (by omega)]
  have e (w : List Bool) (l : w.length≤max x.length y.length) : store w ((-1-z).toNat/372)=false := by
    rw [store,List.getElem?_eq_none (by omega)]
    rfl
  dsimp only
  rw [e x (by omega),e y (by omega),Int.zero_sub]
  rfl

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
