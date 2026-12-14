import Rule30.QuickLibrarySealBarrier

/-!
Any finite nonempty disturbance reaches arbitrarily low ray indices.
A reached ray at an interior time gives a reached ray one or two
places lower, at most two ticks earlier or five ticks later. Thus the
original patch can supply a lower bound on where to search for the
first nonreturn at each period.
-/
namespace Rule30.Quick.Seven.Library.Seal
open Braid

structure Patch (x : Row) (l h : Int) : Prop where
  low : ∀ i<l, x i=plate i
  high : ∀ i>h, x i=plate i
  changed : x≠plate

variable {x : Row} {l h r : Int} {t n : Nat}

private theorem next (ht : 2≤t) (hit : moving x t r≠field t r) :
    ∃ s j, t≤s+2 ∧ s≤t+5 ∧ r-2≤j ∧ j<r ∧ moving x s j≠field s j := by
  apply Classical.byContradiction
  intro no
  have eq (s : Nat) (hs : s≤7) (j : Int) (hj : r-2≤j) (lt : j<r) :
      moving (moving x (t-2)) s j=field (t-2+s) j := by
    rw [←moving_add]
    apply Decidable.byContradiction
    exact fun e => no ⟨_,_,by omega,by omega,hj,lt,e⟩
  have b := barrier (moving x (t-2)) (t-2) r (fun s hs =>
      ⟨eq s hs _ (by omega) (by omega),eq s hs _ (by omega) (by omega)⟩)
  rw [←moving_add,Nat.sub_add_cancel ht] at b
  exact hit b

theorem spread (ht : 2*n≤t) (hit : moving x t r≠field t r) :
    ∃ s j, t≤s+2*n ∧ s≤t+5*n ∧ r-2*↑n≤j ∧ j≤r-↑n ∧
      moving x s j≠field s j := by
  induction n generalizing t r with
  | zero => exact ⟨t,r,by omega,by omega,by omega,by omega,hit⟩
  | succ n ih =>
    obtain ⟨s,j,a,b,c,d,e⟩ := next (by omega) hit
    obtain ⟨u,k,f,g,l,h,v⟩ := ih (by omega) e
    exact ⟨u,k,by omega,by omega,by omega,by omega,v⟩

theorem Patch.reaches (g : Patch x l h) (n : Nat) :
    ∃ s≤7*n, ∃ j≤h-↑n, moving x s j≠field s j := by
  obtain ⟨r,k⟩ := exists_rightmost g.changed g.high
  have le : r≤h := Int.le_of_not_gt (fun e => k.1 (g.high _ e))
  have hit : moving x (2*n) r≠field (2*n) r := by
    rw [←diagram]
    exact (k.after _).1
  obtain ⟨s,j,_,u,_,v,hit⟩ := spread (Nat.le_refl _) hit
  exact ⟨s,by omega,j,by omega,hit⟩

theorem Patch.before (g : Patch x l h) (i : Int) (hi : i+2*↑t<l) :
    moving x t i=field t i := by
  rw [←diagram]
  apply light_cone
  intro j _ hj
  exact g.low _ (by omega)

theorem above {y : Row} (eq : ∀ i>r, x i=y i) (t : Nat) (i : Int) (gt : r<i) :
    moving x t i=moving y t i := by
  apply light_cone
  intro j hj _
  exact eq _ (by omega)

private theorem bounded (x : Row) (e : moving x (72*n)=x) (pos : 0<n) (s : Nat)
    (i : Int) (diff : moving x s i≠field s i) :
    ∃ t<72*n, moving x t i≠field t i := by
  induction s using Nat.strongRecOn with
  | ind s ih =>
    by_cases b : s<72*n
    · exact ⟨s,b,diff⟩
    rw [show s=72*n+(s-72*n) by omega,moving_add,e,period] at diff
    exact ih (s-72*n) (by omega) diff

theorem Patch.noReturn (g : Patch x l h) (n : Nat) (pos : 0<n) : moving x (72*n)≠x := by
  intro e
  obtain ⟨s,_,j,gt,a⟩ := g.reaches (h-l+2*↑(72*n:Nat)+1).toNat
  obtain ⟨t,lt,k⟩ := bounded x e pos s j a
  exact k (g.before _ (by omega))

def periodAt (n : Nat) := 72*2^n

theorem double (n : Nat) : periodAt (n+1)=2*periodAt n := by
  unfold periodAt
  rw [Nat.pow_succ]
  omega

theorem positive (n : Nat) : 0<periodAt n := Nat.mul_pos (by decide) (Nat.two_pow_pos _)

/-- A period-nine right exterior suffices to restore any specified finite window. -/
theorem hold (high : ∀ i>h, x i=plate i) (n t : Nat) (i : Int) (gt : h-↑n<i) :
    moving x (periodAt n+t) i=moving x t i := by
  have top (k : Int) (neg : k<0) : Cascade.frame x h (0+72) k=Cascade.frame x h 0 k := by
    have b := above high (72*1+0) (h-k) (by omega)
    rw [diagram,period,←show plate=field 0 from rfl,←high _ (by omega)] at b
    simpa only [Cascade.frame,moving,Nat.zero_add,Nat.mul_one,Nat.add_zero,Int.natCast_zero,
      Int.add_zero,run,show h+↑(72:Nat)-k=h-k+↑(72:Nat) by omega] using b
  have a := Cascade.repeat_from_tail x h 0 72 top n t (h-i) (by omega)
  rw [Nat.zero_add,Nat.add_comm] at a
  simpa only [Cascade.frame,moving,periodAt,show ∀ t : Nat, h+↑t-(h-i)=i+↑t by intro; omega]
    using a

/-- The interval is finite even when the patch is supplied only by bounds. -/
theorem Patch.locate (g : Patch x l h) (n : Nat) :
    ∃ r : Int, l-2*↑(periodAt n)≤r ∧ r≤h-↑n ∧ Flip x (periodAt n) r := by
  have diff : x≠moving x (periodAt n) := Ne.symm (g.noReturn _ (Nat.two_pow_pos n))
  have eq (i : Int) (gt : h-↑n<i) : x i=moving x (periodAt n) i := by
    simpa only [Nat.add_zero,moving_zero] using (hold g.high n 0 i gt).symm
  obtain ⟨r,b⟩ := exists_rightmost diff eq
  refine ⟨r,?_,Int.le_of_not_gt (fun e => b.1 (eq _ e)),b⟩
  apply Int.le_of_not_gt
  intro e
  have lo := g.before (t:=periodAt n) r (by omega)
  rw [periodAt,←Nat.add_zero (72*2^n),period] at lo
  exact b.1 ((g.low _ (by omega)).trans lo.symm)

end Rule30.Quick.Seven.Library.Seal
