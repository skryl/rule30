import Rule30.CompassQueueDegree

/-!
Odd parity forces individual dependence at every position.
A bounded search on the blank panel chooses one capture date for
a whole width. The delay parameter is a lower bound in strobes.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Degree
open Pulse (Word)
open Station (seek scans)

theorem sensitive (m i : Nat) (g : Word → Bool) (a : i<m) (h : full m g) :
    ∃ l r : Word, l.length=i ∧ l.length+1+r.length=m ∧
      g (l++false::r)≠g (l++true::r) := by
  induction m generalizing g with
  | zero => omega
  | succ m ih =>
    unfold full at h
    rw [cube] at h
    by_cases e : i=m
    · have ne : ¬∀ w : Word, w.length=m → g (w++[false])=g (w++[true]) := by
        intro t
        rw [cube_congr (f:=fun w => g (w++[false])) (g:=fun w => g (w++[true])) t] at h
        simp at h
      obtain ⟨l,v⟩ := Classical.not_forall.mp ne
      have p : l.length=m := by
        by_cases h : l.length=m
        · exact h
        exact False.elim (v (by intro t;contradiction))
      exact ⟨l,[],by omega,by simp [p],fun eq => v (fun _ => eq)⟩
    obtain ⟨b,v⟩ : ∃ b : Bool, full m (fun w => g (w++[b])) := by
      have t : ∀ x y : Bool, (x ^^ y)=true → x=true ∨ y=true := by decide
      rcases t _ _ h with u|u
      · exact ⟨false,u⟩
      exact ⟨true,u⟩
    obtain ⟨l,r,p,c,d⟩ := ih _ (by omega) v
    exact ⟨l,r++[b],p,by simp;omega,by simpa using d⟩

def first (f : Nat → Bool) (u : Nat) := if f 0 then 0 else seek f u

theorem find {f : Nat → Bool} {u : Nat} (a : ∃ v≤u, f v=true) :
    first f u≤u ∧ f (first f u)=true := by
  unfold first
  cases e : f 0 with
  | true => exact ⟨Nat.zero_le _,e⟩
  | false =>
    rcases scans _ e u with ⟨_,g⟩|⟨_,l,b,_⟩
    · obtain ⟨v,h,d⟩ := a
      exact False.elim (Bool.false_ne_true ((g v h).symm.trans d))
    exact ⟨l,b⟩

def check (q : Panel) (m k t u : Nat) :=
  cube m (fun w => tap q k (t+u+launch 0 w))

def date (q : Panel) (m k t : Nat) :=
  t+first (check q m k t) (2^k-order m)

theorem timing (q : Panel) {m k : Nat} (t : Nat) (a : 3*m≤k) :
    t≤date q m k t ∧ date q m k t≤t+(2^k-order m) ∧
    full m (fun w => tap q k (date q m k t+launch 0 w)) := by
  have b : order m≤2^k := Nat.le_trans (Nat.le_of_lt (small m))
    (Nat.pow_le_pow_right (by decide) a)
  have d : diff (tap q k) (order m+(2^k-order m)) (t+base m)=true := by
    rw [Nat.add_sub_of_le b,top]
  obtain ⟨u,l,e⟩ := descend _ _ _ _ d
  have x : check q m k t u=true := by
    rw [check,coefficient,show t+u+base m=t+base m+u by omega]
    exact e
  obtain ⟨h,g⟩ := find (f:=check q m k t) ⟨u,l,x⟩
  exact ⟨Nat.le_add_right ..,Nat.add_le_add_left h _,g⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Degree
