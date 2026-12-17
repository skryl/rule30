import Rule30.PentaTollSwiftBootReachPair
import Rule30.PentaTollSwiftBootSparseAlternating

/-! The eastern search radius for a specific candidate can be
computed by one backward path through its own Rule 30 orbit.
Deleting every marker east of this radius preserves the radius
itself, all the pickups, and the counter test at that horizon. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Sparse.Alternating
open Solo (seen)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1800000

def reach (n : Nat) (u : List Nat) :=
  (Reach.quick (install u) (69537*(n-1)) 220-220).toNat

theorem limit (n : Nat) (u : List Nat) :
    reach n u≤69537*(n-1) ∧ reach n u≤radius n := by
  have := Reach.bounds (install u) (69537*(n-1)) 220
  have := (Reach.tight (install u) (69537*(n-1)) 220).2
  unfold radius reach
  omega

variable {u v : List Nat} {n : Nat}

theorem short (h : ∀i,i<reach n u → (i∈u ↔ i∈v)) :
    reach n u=reach n v ∧ ∀j,j<n → seen (install u) j=seen (install v) j := by
  have f : ∀i,i≤Reach.quick (install u) (69537*(n-1)) 220 → install u i=install v i := by
    intro i l
    exact agree u v _ h i (by unfold reach;omega)
  have r := Reach.screens (Int.le_refl 220) f
  refine ⟨by rw [reach,reach,r.1],?_⟩
  intro j l
  exact r.2.2 (69537*j) (by omega) 220 (Int.le_refl _)

theorem outputs (h : ∀j,j<n → seen (install u) j=seen (install v) j) (j : Nat) (l : j<n) :
    Solo.Transfer.send (install u) j=Solo.Transfer.send (install v) j := by
  have f : Solo.Transfer.Live (install u) := Solo.Transfer.live false _
  have g : Solo.Transfer.Live (install v) := Solo.Transfer.live false _
  have p : Solo.Down.q (install u) j=Solo.Down.q (install v) j := by
    cases j with
    | zero => rw [Solo.Down.initial,Solo.Down.initial]
    | succ j => exact h j (by omega)
  rw [f.output,g.output,p,h j l]

theorem adapt (b : Nat) (h : ∀i,i<reach n u → (i∈u ↔ i∈v)) : check b u n ↔ check b v n := by
  have g := (short h).2
  have m (j : Nat) (l : j≤n) :
      Solo.Transfer.pending (install u) 0 (Solo.Transfer.word 0 b) j=
      Solo.Transfer.pending (install v) 0 (Solo.Transfer.word 0 b) j := by
    induction j with
    | zero => rw [Solo.Transfer.pending,Solo.Transfer.pending]
    | succ j ih =>
      rw [Solo.Transfer.pending,Solo.Transfer.pending,ih (by omega),outputs g _ (by omega)]
  rw [test,test]
  constructor <;> intro f j l
  · rw [←m _ (by omega),←g _ (by omega)];exact f j l
  rw [m _ (by omega),g _ (by omega)];exact f j l

def within (n : Nat) (u : List Nat) := u.filter (fun i=>decide (i<reach n u))

theorem reduce (b n : Nat) (u : List Nat) :
    reach n u=reach n (within n u) ∧ (check b u n ↔ check b (within n u) n) := by
  have h : ∀i,i<reach n u → (i∈u ↔ i∈within n u) := by
    intro i l
    simp [within,l]
  exact ⟨(short h).1,adapt b h⟩

def bounded (b k n : Nat) :=
  ∃s : List Nat,s.length≤k ∧ (∀i,i∈s → i<reach n s) ∧ check b s n

theorem smaller (b k n : Nat) : bounded b k n ↔ Finite (check b) radius k n := by
  constructor
  · rintro ⟨s,l,a,v⟩
    exact ⟨s,l,fun i t=>Nat.lt_of_lt_of_le (a i t) (limit n s).2,v⟩
  rintro ⟨s,l,_,v⟩
  obtain ⟨e,h⟩ := reduce b n s
  refine ⟨within n s,Nat.le_trans (List.length_filter_le _ _) l,?_,h.mp v⟩
  intro i a
  rw [←e]
  exact of_decide_eq_true (List.mem_filter.mp a).2

theorem compact (b k : Nat) :
    (∀n,bounded b k n) ↔ ∃s : List Nat,s.length≤k ∧ Solo.Transfer.Infinite (install s) b := by
  simp only [smaller,criterion]

end Rule30.Penta.Toll.Swift.Hold.Boot.Sparse.Alternating
