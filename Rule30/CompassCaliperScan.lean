import Rule30.CompassSwingTwin

/-!
At each strobe the upper probe starts at ray −2.
The lower head starts at or to the left of the leftmost one.
Move inward until the upper probe hits a one. The lower
head stops at its first one. Return through the same blank
gap, with both heads moving. Only the lower position changes.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Caliper
open Center (Edge)
open ForwardTandem (High blank clear)

def toward (x : Row) (l : Int) := if x l then l else l+1

inductive Down (x : Row) : Int → Int → Int → Int → Bool → Prop
  | stop {u l} : x (u-1)=true → Down x u l (u-1) (toward x l) (x l)
  | more {u l v j f} : x (u-1)=false → Down x (u-1) (toward x l) v j f →
      Down x u l v j (x l || f)

inductive Up (x : Row) : Int → Int → Int → Prop
  | stop {u l} : x (u+1)=true → Up x u l (l-1)
  | more {u l j} : x (u+1)=false → Up x (u+1) (l-1) j → Up x u l j

def Scan (x : Row) (l : Int) (f : Bool) (j : Int) :=
  ∃ v k, Down x (-2) l v k f ∧ Up x v k j

variable {x : Row} {u l v j w k e r : Int} {f g : Bool}

theorem Down.unique (a : Down x u l v j f) (b : Down x u l w k g) :
    v=w ∧ j=k ∧ f=g := by
  induction a generalizing w k g with
  | stop h => cases b <;> simp_all
  | more h _ ih =>
    cases b with
    | stop z => rw [z] at h;contradiction
    | more _ y =>
      obtain ⟨rfl,rfl,rfl⟩ := ih y
      exact ⟨rfl,rfl,rfl⟩

theorem Up.unique (a : Up x u l j) (b : Up x u l k) : j=k := by
  induction a generalizing k with
  | stop h => cases b <;> simp_all
  | more h _ ih =>
    cases b with
    | stop z => rw [z] at h;contradiction
    | more _ y => exact ih y

theorem Scan.unique (a : Scan x l f j) (b : Scan x l g k) : f=g ∧ j=k := by
  obtain ⟨_,_,d,h⟩ := a
  obtain ⟨_,_,a,b⟩ := b
  obtain ⟨rfl,rfl,rfl⟩ := d.unique a
  exact ⟨rfl,h.unique b⟩

theorem lower (h : Edge x e) (a : l≤e) :
    x l=decide (e≤l) ∧ toward x l=min e (l+1) := by
  rcases (show l=e ∨ l<e by omega) with g|g
  · subst l
    simp [toward,h.1] <;> omega
  rw [toward,h.2 l g,if_neg (by decide),Int.min_eq_right (by omega)]
  exact ⟨(decide_eq_false (by omega)).symm,rfl⟩

theorem down (h : Edge x e) (a : l≤e) (p : High x r) (b : r<u) (c : u≤ -2) :
    Down x u l r (min e (l+(u-r))) (decide (e<l+(u-r))) := by
  induction n : (u-r).toNat generalizing l u with
  | zero => omega
  | succ n ih =>
    obtain ⟨d,t⟩ := lower h a
    by_cases z : r=u-1
    · subst r
      rw [show u-(u-1)=1 by omega,←t,show decide (e<l+1)=x l by
        rw [d,Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq];omega]
      exact .stop p.2.1
    have y := ih (l:=toward x l) (u:=u-1) (by rw [t];omega) (by omega)
      (by omega) (by omega)
    have m := Down.more (u:=u) (p.2.2 (u-1) (by omega) (by omega)) y
    rw [d,t,show min e (min e (l+1)+(u-1-r))=min e (l+(u-r)) by omega,
      show (decide (e≤l) || decide (e<min e (l+1)+(u-1-r)))=decide (e<l+(u-r)) by
        rw [Bool.eq_iff_iff,Bool.or_eq_true];simp only [decide_eq_true_eq];omega] at m
    exact m

theorem up (s : x (-2)=true) (p : High x r) (b : r≤u) (c : u< -2) (l : Int) :
    Up x u l (l+2+u) := by
  induction n : (-2-u).toNat generalizing u l with
  | zero => omega
  | succ n ih =>
    by_cases z : u+1= -2
    · rw [show l+2+u=l-1 by omega]
      exact .stop (by rw [z,s])
    rw [show l+2+u=l-1+2+(u+1) by omega]
    exact .more (p.2.2 _ (by omega) (by omega)) (ih (by omega) (by omega) _ (by omega))

theorem scan (s : x (-2)=true) (p : High x r) (h : Edge x e) (a : l≤e) :
    Scan x l (decide (e+2+r<l)) (min l (e+2+r)) := by
  have z := down h a p p.1 (Int.le_refl _)
  have k := up s p (Int.le_refl _) p.1 (min e (l+(-2-r)))
  rw [show decide (e<l+(-2-r))=decide (e+2+r<l) by
    rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq];omega] at z
  rw [show min e (l+(-2-r))+2+r=min l (e+2+r) by omega] at k
  exact ⟨_,_,z,k⟩

theorem record (s : x (-2)=true) (p : High x r) (h : Edge x e) (a : u< -2) :
    Scan x (e+2+u) (blank x u) (e+2+min u r) := by
  rw [show blank x u=decide (e+2+r<e+2+u) by
    rw [Bool.eq_iff_iff,clear,decide_eq_true_eq]
    constructor
    · intro b
      by_cases z : u≤r
      · have f := b r z p.1;rw [p.2.1] at f;contradiction
      omega
    intro b i l v
    exact p.2.2 _ (by omega) v,
    show e+2+min u r=min (e+2+u) (e+2+r) by omega]
  exact scan s p h (by omega)

theorem edgeScan (s : x (-2)=true) (p : High x r) (h : Edge x e) :
    Scan x e true (e+2+r) := by
  have := p.1
  have a := scan s p h (Int.le_refl _)
  rwa [decide_eq_true (by omega : e+2+r<e),Int.min_eq_right (by omega)] at a

end Rule30.Rotor.Front.Pair.Compass.Caliper
