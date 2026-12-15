import Rule30.CompassTrestleFlight

/-!
The first leg tests the current power. A failure repeats its duration
once, doubling the period stored for the next leg. Subsequent failures
keep doubling. The tests are sole branches apart from coincidences.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Trestle

open Ruler (frame)
open ForwardLocal (signal sample offset)

inductive Series (l : Bool) : Bool → Row → Bank → Nat → Row → Bank → Prop
  | stop {e x z n y v} : Flight e l x z false n y v true → Series l e x z n y v
  | next {e x z n y v k u w} : Flight e l x z false n y v false →
      Series l true y v k u w → Series l e x z (n+k) u w

variable {x y y' : Row} {e l : Bool} {z v v' : Bank} {m n i h d j k : Nat}

theorem Series.unique (a : Series l e x z m y v)
    (b : Series l e x z n y' v') : m=n ∧ y=y' ∧ v=v' := by
  induction a generalizing n y' v' with
  | stop a =>
    cases b with
    | stop g => obtain ⟨rfl,rfl,rfl,_⟩ := a.unique g;exact ⟨rfl,rfl,rfl⟩
    | next g _ => obtain ⟨_,_,_,u⟩ := a.unique g;contradiction
  | next a _ ih =>
    cases b with
    | stop g => obtain ⟨_,_,_,u⟩ := a.unique g;contradiction
    | next g b =>
      obtain ⟨rfl,rfl,rfl,_⟩ := a.unique g
      obtain ⟨rfl,rfl,rfl⟩ := ih b
      exact ⟨rfl,rfl,rfl⟩

theorem readWindow (l : Bool) (x : Row) (a : h≤m) (n : Nat) :
    Clear l (frame x n) m h ↔ signal h l (sample h l x (n+m)) := by
  rw [ForwardLocal.window]
  constructor
  · intro u
    refine ⟨by omega,?_⟩
    intro t b c
    have r := u (t-n) (by omega) (by omega)
    rwa [←Ruler.add,Nat.add_sub_of_le (show n≤t by omega)] at r
  rintro ⟨_,u⟩
  intro t b c
  rw [←Ruler.add]
  exact u _ (by omega) (by omega)

def entry (d j : Nat) (e : Bool) := if e then period d j else 0

theorem endTime (d j : Nat) (e : Bool) :
    entry d j e+period d j=period d (raise e j) := by
  cases e <;> simp [entry,raise,nextPeriod] <;> omega

private theorem climb (g : h≤period d j) (a : raise e j≤k)
    (b : ∀ i, i<k → ¬signal h l (sample h l x (period d i)))
    (c : signal h l (sample h l x (period d k))) :
    Series l e (frame x (entry d j e)) (home d j h) (period d k-entry d j e)
      (frame x (period d k)) (home d k h) := by
  induction w : k-raise e j generalizing e j with
  | _ =>
    obtain ⟨t,q,u⟩ := flight e l (frame x (entry d j e)) g
    rw [readWindow _ _ g,endTime] at u
    rw [←Ruler.add,endTime] at q
    have z := endTime d j e
    first
    | have y : k=raise e j := by omega
      rw [y] at c ⊢
      rw [u.mpr c] at q
      rw [show period d (raise e j)-entry d j e=period d j by omega]
      exact .stop q
    | rename_i m ih
      have y : raise e j<k := by omega
      have r : t=false := by
        cases v : t
        · rfl
        exact False.elim (b _ y (u.mp v))
      rw [r] at q
      have g' : h≤period d (raise e j) := by omega
      have o : period d (raise e j)≤period d k :=
        ForwardLocal.within d (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt y))
      rw [show period d k-entry d j e=period d j+(period d k-period d (raise e j)) by omega]
      exact .next q (ih (e:=true) g' y (by change k-(raise e j+1)=m;omega))


theorem series (g : h≤period d j) (a : j≤k)
    (b : ∀ i, i<k → ¬signal h l (sample h l x (period d i)))
    (c : signal h l (sample h l x (period d k))) :
    Series l false x (home d j h) (period d k) (frame x (period d k)) (home d k h) := by
  simpa only [entry,Bool.false_eq_true,if_false,Ruler.origin,Nat.sub_zero] using
    climb (e:=false) g a b c

end Rule30.Rotor.Front.Pair.Compass.Trestle
