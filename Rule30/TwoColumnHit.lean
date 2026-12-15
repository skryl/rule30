import Rule30.TwoColumnSchedule

/-!
A firing time determines the ordinal of the clause, its exact source
depth, and the unique successful first-halt path. Every such source
path also yields a real firing time.
-/
namespace Rule30.Two.Column.Path
open Ray (Table State)
open Reach
variable {m : Nat} (p : Table m) (s : State m) (b : Nat)

def hit (t : Nat) := detector.fires (run (initial p s b) t)

theorem decode {t h : Nat} (l : tick s.pc b h≤t) (r : t<tick s.pc b (h+1))
    (g : hit p s b t) :
    ∃ j, ∃ u : j<(batch s.pc b h).length, t=13*(count s.pc b h+j)+1 ∧
      First.verdict p s (batch s.pc b h)[j]=true := by
  obtain ⟨k,rfl,e⟩ := (allTicks _ _).mp g
  unfold tick at l r
  rw [more] at r
  let j := k-count s.pc b h
  have a : k=count s.pc b h+j := by unfold j;omega
  rw [input,a] at e
  by_cases f : j<(batch s.pc b h).length
  · rw [active _ _ _ _ f] at e
    exact ⟨j,f,by omega,(accepted p (List.getElem_mem f)).mp e⟩
  rw [show j=(batch s.pc b h).length by omega,blank] at e
  contradiction

theorem stage {h : Nat} (c : covers s b) :
    (∃ t, tick s.pc b h≤t ∧ t<tick s.pc b (h+1) ∧ hit p s b t) ↔
      First.atStep p s h := by
  constructor
  · rintro ⟨t,l,r,g⟩
    obtain ⟨j,u,_,v⟩ := decode p s b l r g
    exact (exists_iff p c).mp ⟨_,List.getElem_mem u,(accepted p (List.getElem_mem u)).mpr v⟩
  intro v
  obtain ⟨w,a,g⟩ := (exists_iff p c).mpr v
  obtain ⟨j,u,rfl⟩ := List.getElem_of_mem a
  refine ⟨13*(count s.pc b h+j)+1,by unfold tick;omega,by rw [tick,more];omega,?_⟩
  apply (testAt _ _).mpr
  rw [input,active _ _ _ _ u]
  exact g

theorem locate_hit {t : Nat} (v : hit p s b t) :
    ∃ h, tick s.pc b h≤t ∧ t<tick s.pc b (h+1) := by
  obtain ⟨k,rfl⟩ := sync _ v
  obtain ⟨h,l,u⟩ := locate s.pc b k
  exact ⟨h,by unfold tick;omega,by unfold tick;omega⟩

theorem unique {i j : Nat} (a : hit p s b i) (d : hit p s b j) : i=j := by
  obtain ⟨h,l,r⟩ := locate_hit p s b a
  obtain ⟨k,u,v⟩ := locate_hit p s b d
  obtain ⟨x,hx,f,hf⟩ := decode p s b l r a
  obtain ⟨y,hy,g,hg⟩ := decode p s b u v d
  have same := First.unique p s _ _ hf hg
  have z : h=k := by
    have q := congrArg List.length same
    rw [(member (List.getElem_mem hx)).1,(member (List.getElem_mem hy)).1] at q
    exact q
  subst k
  have e := List.pairwise_iff_getElem.mp (distinct s.pc b h)
  rcases Nat.lt_trichotomy x y with s|s|s
  · exact False.elim (e _ _ hx hy s same)
  · omega
  exact False.elim (e _ _ hy hx s same.symm)

theorem any (c : covers s b) :
    Halts (step p) (stopped p) s ↔ detector.eventually (initial p s b) := by
  constructor
  · rintro ⟨h,g⟩
    obtain ⟨i,_,a⟩ := (First.early p s h).mpr ⟨h,by omega,g⟩
    obtain ⟨t,_,_,u⟩ := (stage p s b c).mpr a
    exact ⟨t,u⟩
  rintro ⟨t,g⟩
  obtain ⟨i,u,v⟩ := locate_hit p s b g
  exact ⟨i,((stage p s b c).mp ⟨t,u,v,g⟩).1⟩

end Rule30.Two.Column.Path
