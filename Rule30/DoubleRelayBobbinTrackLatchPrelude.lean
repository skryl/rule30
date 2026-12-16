import Rule30.DoubleRelayBobbinTrackLatchFill

/-! An arbitrarily long initial sequence of exact halving sweeps.
The ignored positions change the physical launch dates but leave
the final five-letter word untouched. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Silence
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

variable {R d k : Nat}

theorem tile_pick (u : Word) (h : 0<R) (l : u.length=R)
    {b : Bool} (q : u[0]?=some b) : pick R 0 u=[b] := by
  have f := pick_length_of_dvd h h u l (Nat.dvd_refl R)
  rw [Nat.div_self h] at f
  obtain ⟨c,e⟩ := List.length_eq_one_iff.mp f
  have a := pick_at_of_pos h 0 u 0
  rw [Nat.mul_zero,Nat.add_zero,q,e] at a
  rw [e,show c=b from Option.some.inj a]

theorem front_pick (u v : Word) (h : 0<R) (l : u.length=R)
    {b : Bool} (q : u[0]?=some b) : pick R 0 (u++v)=[b]++pick R 0 v := by
  rw [pick_append h h,tile_pick u h l q,l,Nat.mod_self,Nat.sub_zero,Nat.zero_add,Nat.mod_self]

theorem selected (h : 0<d) (l : d*(k+1)<R) (b : Bool) :
    pick R 0 (pair R d k b)=Pair.word b := by
  have t := room l
  have q : 0<R := by omega
  have a : (first R d k b)[0]?=some false := by
    rw [first,List.getElem?_append_left (by rw [Z_length];exact h)]
    simp [Z,h]
  have y : (Z R)[0]?=some false := by simp [Z,q]
  have z : (third R d b)[0]?=some b := by simp [third,tile]
  rw [pair,front_pick _ _ q (first_length h l b) a,front_pick _ _ q (Z_length R) y,
    front_pick _ _ q (third_length h t b) z,show 2*R=R+R by omega,Z_add,
    front_pick _ _ q (Z_length R) y,tile_pick _ q (Z_length R) y]
  rfl

theorem price (P w : Word) : Weave.cost (machine P).compile (false,w)=20*w.length := by
  have size (b : Bool) : (Weave.middle ((machine P).route false b)).length=12 := by
    cases b <;> rfl
  have f : (Weave.middle (w.flatMap ((machine P).route false))).length=12*w.length := by
    induction w with
    | nil => rfl
    | cons b w ih =>
      rw [List.flatMap_cons,Weave.middle,List.flatMap_append,List.length_append,
        ←Weave.middle,←Weave.middle,size,ih,List.length_cons,Nat.mul_succ,Nat.add_comm]
  change 8*w.length+(Weave.middle (w.flatMap ((machine P).route false))).length=_
  omega

theorem selected_at (P w : Word) (h n : Nat) (l : w.length=2^h*n) :
    (machine P).state (false,w) h=(false,pick (2^h) 0 w) ∧
    iterateSource CTS.next (initial P w) (40*(2^h-1)*n)=initial P (pick (2^h) 0 w) := by
  induction h generalizing n with
  | zero =>
    have a : pick (2^0) 0 w=w := by
      apply List.ext_getElem?
      intro i
      rw [pick_at_of_pos (Nat.two_pow_pos _),Nat.pow_zero,Nat.one_mul,Nat.add_zero]
    rw [a]
    exact ⟨rfl,by simp [iterateSource]⟩
  | succ h ih =>
    rw [Nat.pow_succ,Nat.mul_assoc] at l
    obtain ⟨y,x⟩ := ih (2*n) l
    let u := pick (2^h) 0 w
    have a : u.length=2*n := by
      rw [show u=pick (2^h) 0 w from rfl,
        pick_length_of_dvd (Nat.two_pow_pos h) (Nat.two_pow_pos h) w l
          (Nat.dvd_mul_right _ _),Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
    have b : Track.thin u=pick (2^(h+1)) 0 w := by
      apply List.ext_getElem?
      intro i
      rw [thin_at,show u=pick (2^h) 0 w from rfl,pick_at_of_pos (Nat.two_pow_pos _),
        pick_at_of_pos (Nat.two_pow_pos _),Nat.pow_succ,Nat.mul_assoc]
    have e : (machine P).turn (false,u)=(false,pick (2^(h+1)) 0 w) := by
      rw [halve,a,b,show (2*n)%2=0 by omega];rfl
    refine ⟨by rw [Weave.Machine.state,y];exact e,?_⟩
    have pos := Nat.two_pow_pos h
    have t : 40*(2^(h+1)-1)*n=40*(2^h-1)*(2*n)+Weave.cost (machine P).compile (false,u) := by
      rw [price,a,←Nat.mul_assoc _ 2 n,←Nat.mul_assoc 20 2 n,←Nat.add_mul,Nat.pow_succ]
      congr 1;omega
    rw [t,Code.plus,x]
    exact (Weave.step _ _).trans (congrArg (Weave.start (machine P).compile)
      (((machine P).exactly _).trans e))

theorem prepared (h : Nat) (x : 0<d) (l : d*(k+1)<2^h) (b : Bool) :
    let u := pair (2^h) d k b
    (machine Pair.payload).state (false,u) h=(false,Pair.word b) ∧
    iterateSource CTS.next (initial Pair.payload u) (200*(2^h-1))=
      initial Pair.payload (Pair.word b) := by
  have t := selected_at Pair.payload _ h 5 (pair_length x l b)
  rw [selected x l b,show 40*(2^h-1)*5=200*(2^h-1) by omega] at t
  exact t

end Rule30.DoubleRelay.Bobbin.Track.Latch.Silence
