import Rule30.CompassQueueFlareReelSerialRay

/-!
The first independently loaded one forms a permanent shield. Every later assigned site is
strictly east of the protected window, even when another high is loaded on every subsequent
opportunity.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Reel.Serial

open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice slide slideRun slideWord)
open Mill.Socket (bare clock Quiet Hit)
open Drift.Scan (yes date)
open Spool (first_step first_zero second_step second_zero)
open Center (word_bit)
open Center.Reverse (word short)
set_option Elab.async false

variable {v : Word} {n i j t m k s p r : Nat} {x d : Int} {y z : Row} {b : Bool}

def barrier (n i : Nat) := wall n i (n+i)

theorem agrees (a : Cut.Locked (slide y d) r) (e : ∀x,x<d+15 → z x=y x) :
    Cut.Locked (slide z d) r := by
  have g (x : Int) (l : x<15) : slide z d x=slide y d x := by
    rw [slide,slide,e _ (by omega)]
  refine ⟨fun x h => (g x (by omega)).trans (a.1 x h),?_⟩
  have w : word (slide z d) 6 9=word (slide y d) 6 9 := by
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases h : j<9
    · rw [word_bit _ _ h,word_bit _ _ h,g _ (by omega)]
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short _ _ _)
      (Nat.pow_le_pow_right (by decide) (by omega : 9≤j))),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short _ _ _)
        (Nat.pow_le_pow_right (by decide) (by omega : 9≤j)))]
  rw [w]
  exact a.2

theorem untouched (l : k≤v.length) (h : ∀j : Fin v.length,v[j.val]=true → k≤j.val)
    (t : Nat) : timeline v k t=run (ground v.length) t := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    have p (t : Nat) := ih (by omega) (fun j e => Nat.le_trans (by omega : k≤k+1) (h j e)) t
    have e : v[k]=false := by
      rw [←Bool.not_eq_true]
      intro a
      have g := h ⟨k,l⟩ a;dsimp only at g;omega
    rw [timeline]
    split
    · exact p t
    rw [assign,List.getElem?_eq_getElem l,e,Option.getD_some,if_neg (by decide),p,
      ←run_add,Nat.add_sub_of_le (by omega)]

theorem start (a : Earliest v i) :
    Cut.Locked (slide (assign v i (timeline v i (dateAt v.length i))) (barrier v.length i)) 0 := by
  obtain ⟨l,h⟩ := a.1
  apply agrees (protect a (by omega : v.length+i≤2*v.length))
  intro x g
  rw [assign,List.getElem?_eq_getElem l,h,Option.getD_some,if_pos rfl,
    untouched (by omega) a.2,Copy.flip,begin,inject,
    only a (by unfold wall at g;omega)]
  simp only [whereAt,dateAt,decide_eq_true_eq]

theorem keep (a : Earliest v i) (l : i<k) (u : dateAt v.length i≤t) :
    Cut.Locked (slide (timeline v k t) (barrier v.length i)) ((t-dateAt v.length i)%11) := by
  induction k generalizing t with
  | zero => omega
  | succ k ih =>
    by_cases e : k=i
    · subst k
      have g := (start a).keep (by decide) (t-dateAt v.length i)
      rw [slideRun,Nat.zero_add] at g
      rw [timeline,if_neg (by omega)]
      exact g
    rw [timeline]
    split
    · exact ih (by omega) u
    have p : dateAt v.length i≤dateAt v.length k := by unfold dateAt loadTime;omega
    have q := ih (by omega) p
    have r : Cut.Locked (slide (assign v k (timeline v k (dateAt v.length k)))
        (barrier v.length i)) ((dateAt v.length k-dateAt v.length i)%11) := by
      apply agrees q
      intro x h
      have g := spacing (by omega : i<k) v.length
      exact assigned (by unfold barrier wall spot loadTime at h;unfold whereAt spot dateAt loadTime;omega) _
    have w := r.keep (by omega) (t-dateAt v.length k)
    rw [slideRun,show ((dateAt v.length k-dateAt v.length i)%11+(t-dateAt v.length k))%11=
      (t-dateAt v.length i)%11 by omega] at w
    exact w

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Reel.Serial
