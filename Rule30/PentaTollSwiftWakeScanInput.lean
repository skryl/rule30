import Rule30.PentaTollSwiftWakeScanPath

/-!
One date-only trajectory works for every finite input. Starting
with the first epoch that includes any nonzero cell, every later
epoch reports. The times and positions checked by the trajectory
are independent of the input. No input length or clock is supplied
to the detector. Its predicate is a single high.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Stream.Scan
set_option Elab.async false
set_option maxHeartbeats 1900000

def hit (x : Row) (e : Nat) := ∃ u,u<duration e ∧ fires x (start e+u)
def first (k : Nat) := 4*((k+3)/4)+3

variable {x : Row} {e k : Nat}

theorem contains (h : Mark x) (a : 3≤e) :
    hit x e ↔ ∃ k,k≤4*radius e ∧ x (-↑k)=true := by
  rw [hit,seen a,interval h a]
  constructor
  · intro no
    apply Classical.byContradiction
    intro none
    apply no
    intro i l r
    by_cases p : 0<i
    · exact (strict h (mark []) _ p).trans (Reach.zeroPrefix _ r)
    cases g : x i
    · rfl
    exact False.elim (none ⟨(-i).toNat,by omega,by rwa [show -(↑(-i).toNat:Int)=i by omega]⟩)
  rintro ⟨k,l,r⟩ f
  have g := f (-↑k) (by omega) (by omega)
  rw [r] at g
  contradiction

theorem words (w : List Bool) (a : 3≤e) :
    hit (machine.row w) e ↔ ∃ k,k≤4*radius e ∧ w[k]?.getD false=true := by
  have v : Mark (machine.row w) := by rw [built];exact mark _
  simp only [contains v a,Stream.literal]

theorem begins (h : Mark x) (v : x (-↑k)=true)
    (earlier : ∀ i,i<k → x (-↑i)=false) (a : 3≤e) :
    hit x e ↔ first k≤e := by
  rw [contains h a]
  constructor
  · rintro ⟨i,l,g⟩
    have z : k≤i := by
      by_cases b : i<k
      · rw [earlier i b] at g;contradiction
      omega
    unfold radius at l
    unfold first
    omega
  intro u
  exact ⟨k,by unfold first at u;unfold radius;omega,v⟩

theorem dark (t : Nat) : ¬fires (row []) t := by
  intro g
  obtain ⟨e,u,a,b,rfl⟩ := guarded (mark []).2.2.2 t g
  obtain ⟨k,_,v⟩ := (contains (mark []) a).mp ⟨u,b,g⟩
  rw [Reach.zeroPrefix _ (by omega)] at v
  contradiction

theorem late (h : Mark x) :
    (∀ lo,∃ t,lo≤t ∧ fires x t) ↔ ∃ k : Nat,x (-↑k)=true := by
  constructor
  · intro f
    obtain ⟨t,_,v⟩ := f 0
    obtain ⟨e,u,a,b,rfl⟩ := guarded h.2.2.2 t v
    obtain ⟨k,_,g⟩ := (contains h a).mp ⟨u,b,v⟩
    exact ⟨k,g⟩
  rintro ⟨k,v⟩ lo
  let e := first k+lo
  have r : 3≤e := by unfold e first;omega
  have b : k≤4*radius e := by unfold radius e first;omega
  obtain ⟨u,_,g⟩ := (contains h r).mpr ⟨k,b,v⟩
  exact ⟨_,by have := size e;unfold e at *;omega,g⟩

theorem literal (w : List Bool) :
    (∀ lo,∃ t,lo≤t ∧ fires (machine.row w) t) ↔ true∈w := by
  have v : Mark (machine.row w) := by rw [built];exact mark _
  rw [late v]
  simp only [Stream.literal]
  constructor
  · rintro ⟨k,f⟩
    by_cases l : k<w.length
    · rw [List.getElem?_eq_getElem l] at f
      have g : w[k]=true := f
      rw [←g];exact List.getElem_mem l
    rw [List.getElem?_eq_none (by omega)] at f
    contradiction
  intro g
  obtain ⟨k,l,r⟩ := List.mem_iff_getElem.mp g
  exact ⟨k,by rw [List.getElem?_eq_getElem l,r];rfl⟩

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Stream.Scan
