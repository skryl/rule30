import Rule30.TrackNeedleReader

namespace Rule30.TrackNeedle
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000

def Same (p q : Nat → Int) (n : Nat) := ∀s,s≤n → p s=q s

variable {p q : Nat → Int} {n b s t a c : Nat}

theorem Same.cut (h : Same p q n) (l : t≤n) : Same p q t :=
  fun i g => h i (Nat.le_trans g l)

theorem sameRecord (h : Same p q n) (l : t≤n) : Record p t ↔ Record q t := by
  unfold Record
  rw [h _ l]
  have e (i : Nat) (s : i<t) := h i (by omega)
  constructor
  · rintro ⟨x,f⟩;exact ⟨x,fun i g => by rw [←e i g];exact f _ g⟩
  rintro ⟨x,f⟩;exact ⟨x,fun i g => by rw [e i g];exact f _ g⟩

theorem First.replace {f g : Nat → Prop} (a : First f s t)
    (h : ∀i,i≤t → (f i ↔ g i)) : First g s t :=
  ⟨a.1,(h t (Nat.le_refl _)).mp a.2.1,fun i l u v =>
    a.2.2 _ l u ((h i (Nat.le_of_lt u)).mpr v)⟩

theorem Walk.later {z : Int} (g : Walk p b s z n) : s≤n := by
  induction g with
  | finish a _ => exact a
  | move _ a _ ih => have := a.1;omega

theorem Walk.replace {z : Int} (a : Walk p b s z n) (h : Same p q n) :
    Walk q b s z n := by
  induction a with
  | finish a f => exact .finish a f
  | move l a next ih =>
    exact .move l (a.replace fun _ g => sameRecord h (Nat.le_trans g next.later)) (ih h)

theorem Flight.replace (a : Flight p b s n) (h : Same p q n) :
    Flight q b s n := by
  obtain ⟨_,a,r⟩ := a
  exact ⟨_,a.replace (fun _ g => sameRecord h (Nat.le_trans g r.later)),r.replace h⟩

theorem Scan.order {f : Int} (g : Scan p s f a c) : s<a ∧ a<c := by
  obtain ⟨l,_,u,v⟩ := g
  exact ⟨l.1,Nat.lt_trans u.1 v.1⟩

theorem Scan.replace {f : Int} (g : Scan p s f a c) (h : Same p q c) : Scan q s f a c := by
  obtain ⟨l,b,u,v⟩ := g
  have z := u.1
  have d := v.1
  refine ⟨l.replace ?_,b,u.replace ?_,v.replace ?_⟩ <;>
    intro i e <;> dsimp only <;> rw [h _ (by omega)]

end Rule30.TrackNeedle
