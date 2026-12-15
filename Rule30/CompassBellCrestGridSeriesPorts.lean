import Rule30.CompassBellCrestGridSeriesSimulation

/-!
One independent physical bit for each potentially active test.
This is a property of the installed row, before any projection
onto the earliest successful site.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split.Grid.Series
open Pulse (Word)

theorem member (h n i : Nat) (w : Word) (l : i+w.length=top h) (k : Nat) :
    (∃ a∈series h n i w,a.m=k) ↔ k=top h ∨ ∃ r,w[r]?=some true ∧ i+r=k := by
  induction w generalizing i with
  | nil => simp [series,stage,eq_comm]
  | cons b w ih =>
    rw [List.length_cons] at l
    specialize ih (i+1) (by omega)
    have f : (stage h n i b).m=if b then i else top h := by
      simp only [stage,Nat.min_eq_left (show i≤top h by omega)]
    rw [series]
    constructor
    · rintro ⟨a,p,g⟩
      rcases List.mem_cons.mp p with rfl|p
      · rw [f] at g
        cases b
        · exact .inl g.symm
        exact .inr ⟨0,rfl,g⟩
      rcases ih.mp ⟨_,p,g⟩ with q|⟨r,q,d⟩
      · exact .inl q
      exact .inr ⟨r+1,by rw [List.getElem?_cons_succ,q],by omega⟩
    intro p
    have u : (k=top h ∨ ∃ r,w[r]?=some true ∧ i+1+r=k) →
        ∃ a∈stage h n i b::series h n (i+1) w,a.m=k := by
      intro e
      obtain ⟨a,y,z⟩ := ih.mpr e
      exact ⟨a,List.mem_cons.mpr (.inr y),z⟩
    rcases p with g|⟨r,q,d⟩
    · exact u (.inl g)
    cases r with
    | zero =>
      have z : b=true := Option.some.inj q
      exact ⟨_,List.mem_cons_self,by rw [f,if_pos z];omega⟩
    | succ r =>
      rw [List.getElem?_cons_succ] at q
      exact u (.inr ⟨r,q,by omega⟩)

theorem injective (h : Nat) {j k : Nat} (e : port h j=port h k) : j=k := by
  rcases Nat.lt_trichotomy j k with g|g|g
  · have := later h g;omega
  · exact g
  have := later h g;omega

theorem stageMember (a : Bank) (k : Nat) :
    (∃ v∈a.stages,v.m=k) ↔ k=top a.h ∨ a.mask[k]?=some true := by
  rw [Bank.stages,member _ _ _ _ (by rw [Nat.zero_add,a.shape])]
  simp

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split.Grid.Series

namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Compare.Series
open Bell.Crest.Scan.Split.Grid.Series (Bank port stageMember injective)

def sensor (h k : Nat) := secondPort .gt (port h k)

theorem sensorIndexed (h : Nat) {j k : Nat} (e : sensor h j=sensor h k) : j=k := by
  apply injective h
  unfold sensor secondPort origin at e;omega

theorem visible (a : Bank) (k : Nat) :
    sensor a.h k∈(sites a).map (secondPort .gt) ↔
      k=Bell.Crest.Scan.Split.Grid.Series.top a.h ∨ a.mask[k]?=some true := by
  rw [←stageMember,List.mem_map]
  constructor
  · rintro ⟨v,t,e⟩
    obtain ⟨u,f,rfl⟩ := List.mem_map.mp t
    exact ⟨u,f,sensorIndexed _ e⟩
  rintro ⟨u,f,rfl⟩
  exact ⟨_,List.mem_map.mpr ⟨_,f,rfl⟩,rfl⟩

theorem bit (a : Bank) (k : Nat) (l : k<a.mask.length) :
    layout a (sensor a.h k)=(if a.mask[k]?=some true then !base (sensor a.h k)
      else base (sensor a.h k)) := by
  have e : sensor a.h k≠firstPort .gt (first a) := Ne.symm (separate _ _ _)
  have t := a.shape
  have q : k≠Bell.Crest.Scan.Split.Grid.Series.top a.h := by omega
  simp only [layout,ridge,e,false_or,visible,q]

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Compare.Series
