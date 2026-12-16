import Rule30.TrackBeaconTransport

/-! A periodic gate on any fixed Script preparation fails even with
the complete initial tape length, a prescribed initial prefix, and
the infinite moving history above an arbitrary fixed cutoff. -/
namespace Rule30.TrackBeacon.Residue.Deck
open DoubleRelay.Bobbin
open Ruler (frame)
set_option Elab.async false

def reverse : Script.Table 4 := fun i =>
  match i.val with
  | 0 => .decY 1 2
  | 1 => .decX 0 3
  | 2 => .incY 2
  | _ => .halt

def Done (p : Script.Table 4) (x y : Nat) :=
  Halts (Two.step p) (Two.stopped p) ⟨0,x,y⟩

theorem smaller (x y : Nat) : Done reverse x y ↔ x<y := by
  let flip : Script.State 4 → Script.State 4 := fun s => ⟨s.pc,s.y,s.x⟩
  have r (s : Script.State 4) :
      flip (Two.step compare s)=Two.step reverse (flip s) := by
    rcases s with ⟨i,u,v⟩
    have a : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by
      have g := i.isLt
      omega
    rcases a with rfl|rfl|rfl|rfl <;> simp [flip,Two.step,compare,reverse] <;>
      try split <;> rfl
  have step (s : Script.State 4) (k : Nat) :
      iterateSource (Two.step reverse) (flip s) k=flip (iterateSource (Two.step compare) s k) := by
    induction k generalizing s with
    | zero => rfl
    | succ k ih => rw [iterateSource,iterateSource,←r,ih]
  have ends (s : Script.State 4) : Two.stopped reverse (flip s) ↔ Two.stopped compare s := by
    rcases s with ⟨i,u,v⟩
    have a : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by have := i.isLt;omega
    rcases a with rfl|rfl|rfl|rfl <;> simp [Two.stopped,compare,reverse,flip]
  rw [←exceeds]
  change Halts _ _ (flip ⟨0,y,x⟩) ↔ Stops _
  exact exists_congr fun k => by rw [step,ends]

abbrev Reading := Word → Nat → Stream → Nat → Row → Prop

namespace Drive
variable (d : Drive)

def Event (b : Int) (k m : Nat) (test : Reading) (w : Word) :=
  ∃t,test (w.take k) w.length (trace b (d.row w)) (t%m) (frame (d.row w) t)

theorem Shadow.transfers {u v : Word} {b : Int} {k m : Nat}
    (s : d.Shadow b k m u v) (test : Reading) :
    d.Event b k m test v → d.Event b k m test u := by
  rintro ⟨t,h⟩
  obtain ⟨_,⟨l,rfl⟩,e⟩ := s.align
  exact ⟨m*l+t,by rw [s.first,s.size,s.movie,Nat.mul_add_mod_self_left,Ruler.add,e];exact h⟩

def Confound (p : Script.Table 4) :=
  ∀b k m,0<m → ∃x y, k<x ∧ k<y ∧ ¬Done p x y ∧ Done p y x ∧
    d.Shadow b k m (Script.input p ⟨0,x,y⟩) (Script.input p ⟨0,y,x⟩)

theorem witness : d.Confound compare ∨ d.Confound reverse := by
  have pick (b : Int) (k m : Nat) (h : 0<m) :
      ∃x y,k<x ∧ x<y ∧ ∀p : Script.Table 4,
       (d.radix.Below X Y →
         d.Shadow b k m (Script.input p ⟨0,y,x⟩) (Script.input p ⟨0,x,y⟩)) ∧
       (d.radix.Below Y X →
         d.Shadow b k m (Script.input p ⟨0,x,y⟩) (Script.input p ⟨0,y,x⟩)) := by
    obtain ⟨M,g,f⟩ := d.hide b k h
    obtain ⟨x,y,l,r,e⟩ := d.radix.together X Y g k
    refine ⟨x,y,l,r,?_⟩
    intro p
    let B := middle p 0
    let C := tail p 0
    obtain ⟨len,same⟩ := common Y lead B C length (Nat.le_of_lt l) (Nat.le_of_lt r)
    rw [shape,shape]
    constructor
    · intro a
      have q := (a.forward (Nat.le_of_lt r)).padded lead B C
      exact f _ _ q (e _ _ _ _).symm (Nat.le_trans len (Nat.le_of_eq q.size.symm)) same.symm
    intro a
    exact f _ _ ((a.reverse (Nat.le_of_lt r)).padded ..) (e _ _ _ _) len same
  rcases Nat.le_total (d.radix.apply X 0) (d.radix.apply Y 0) with a|a
  · right
    intro b k m h
    obtain ⟨x,y,l,r,e⟩ := pick b k m h
    exact ⟨y,x,by omega,l,fun z => Nat.lt_asymm r ((smaller ..).mp z),
      (smaller ..).mpr r,(e reverse).1 ⟨equal,a⟩⟩
  left
  intro b k m h
  obtain ⟨x,y,l,r,e⟩ := pick b k m h
  exact ⟨x,y,l,by omega,fun z => Nat.lt_asymm r ((exceeds ..).mp z),
    (exceeds ..).mpr r,(e compare).2 ⟨equal.symm,a⟩⟩

theorem impossible :
    ∃p : Script.Table 4,(p=compare ∨ p=reverse) ∧
      ∀b k m,0<m → ∀test : Reading, ¬∀x y,
        d.Event b k m test (Script.input p ⟨0,x,y⟩) ↔ Done p x y := by
  have f (p : Script.Table 4) (a : d.Confound p) (b : Int) (k m : Nat) (h : 0<m)
      (test : Reading) :
      ¬∀x y,d.Event b k m test (Script.input p ⟨0,x,y⟩) ↔ Done p x y := by
    intro l
    obtain ⟨x,y,_,_,no,yes,g⟩ := a b k m h
    exact no ((l x y).mp (g.transfers d test ((l y x).mpr yes)))
  rcases d.witness with g|g
  · exact ⟨compare,.inl rfl,f _ g⟩
  exact ⟨reverse,.inr rfl,f _ g⟩

end Drive
end Rule30.TrackBeacon.Residue.Deck
