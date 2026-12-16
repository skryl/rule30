import Rule30.TrackBeaconAutomaton

/-! One swapped pair on one source program hides from all three
preparations at once. Whole-row restarts use a separate translation
on each preparation. -/
namespace Rule30.TrackBeacon.Residue.Deck
open DoubleRelay.Bobbin
open Automaton
set_option Elab.async false

def fixed (x y : Nat) := Script.input reverse ⟨0,x,y⟩

namespace Drive

def usual (d : Drive) := d=beacon ∨ d=standard ∨ d=span

theorem orientation {d : Drive} (h : d.usual) : Ordered d.radix := by
  apply order
  rcases h with rfl|rfl|rfl
  · exact .inl rfl
  · exact .inr (.inl rfl)
  exact .inr (.inr rfl)

theorem earlier {d : Drive} (h : d.usual) {x y : Nat} (g : x≤y) :
    d.radix.Below (fixed y x) (fixed x y) := by
  rw [fixed,fixed,shape,shape]
  exact ((below (orientation h)).forward g).padded ..

theorem summary (d : Drive) (b : Int) (k : Nat) {m : Nat} (h : 0<m) :
    ∃s : Digest,∀x y,k<x → x<y → d.usual →
      s.value (fixed y x)=s.value (fixed x y) → d.Shadow b k m (fixed y x) (fixed x y) := by
  obtain ⟨M,g,f⟩ := d.hide b k h
  refine ⟨Digest.positional d.radix g,?_⟩
  intro x y a e u r
  have l := earlier u (Nat.le_of_lt e)
  refine f _ _ l (Radix.congr g r rfl) ?_ ?_
  · rw [l.size,fixed,shape]
    exact (common Y _ _ _ length (Nat.le_of_lt a) (Nat.le_of_lt e)).1
  rw [fixed,fixed,shape,shape]
  exact (common Y _ _ _ length (Nat.le_of_lt a) (Nat.le_of_lt e)).2.symm

theorem allThree (b : Int) (k : Nat) {m n : Nat} (h : 0<m) (a : Automaton n) :
    ∃x y,k<x ∧ x<y ∧ ¬Done reverse y x ∧ Done reverse x y ∧
      scan a (fixed y x)=scan a (fixed x y) ∧
      ∀d : Drive,d.usual → d.Shadow b k m (fixed y x) (fixed x y) := by
  obtain ⟨s,r⟩ := beacon.summary b k h
  obtain ⟨t,f⟩ := standard.summary b k h
  obtain ⟨v,z⟩ := span.summary b k h
  let combo := (Automaton.summary a).both (s.both (t.both v))
  obtain ⟨x,y,l,e,p⟩ := combo.swapped X Y k
  have labels : combo.value (fixed y x)=combo.value (fixed x y) := by
    rw [fixed,fixed,shape,shape]
    exact (p ..).symm
  obtain ⟨j,q⟩ := (Digest.pair ..).mp labels
  obtain ⟨u,w⟩ := (Digest.pair ..).mp q
  obtain ⟨i,g⟩ := (Digest.pair ..).mp w
  refine ⟨x,y,l,e,fun o => Nat.lt_asymm e ((smaller ..).mp o),
    (smaller ..).mpr e,(same a).mp j,?_⟩
  intro d t
  rcases t with rfl|rfl|rfl
  · exact r x y l e (.inl rfl) u
  · exact f x y l e (.inr (.inl rfl)) i
  exact z x y l e (.inr (.inr rfl)) g

end Drive
end Rule30.TrackBeacon.Residue.Deck
