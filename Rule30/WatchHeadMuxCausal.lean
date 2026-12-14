import Rule30.WatchHeadMuxRun

/-!
Which old cell can change every later address? The exact criterion
also covers intermediate cards that suppress the difference. All
comparisons use a single replacement time and then ordinary evolution.
-/
namespace Rule30.HeadMux
open PhaseReader PhaseReader.Memory.Route Strip

def pass (ds : List Card) (k : Nat) :=
  ∀ i, i<k → (card ds i).a ≠ (card ds i).b

private theorem separate (a b p q : Bool) :
    (!choose a b p) ≠ (!choose a b q) ↔ p ≠ q ∧ a ≠ b := by decide +revert

theorem signals (ds : List Card) (p q : Bool) (k : Nat) :
    address p ds k ≠ address q ds k ↔ p ≠ q ∧ pass ds k := by
  induction k with
  | zero => simp [address,pass]
  | succ k ih =>
    rw [address,address,selected,selected,separate,ih]
    constructor
    · rintro ⟨⟨ne,through⟩,step⟩
      refine ⟨ne,fun i hi => ?_⟩
      by_cases e : i=k
      · exact e.symm ▸ step
      exact through _ (by omega)
    · rintro ⟨ne,through⟩
      exact ⟨⟨ne,fun i hi => through i (by omega)⟩,through k (by omega)⟩

variable {x : Row} {a b p : Bool} {ds : List Card}

/-- The row at the start of the next transaction, after replacing
the two written sites and their address in any active record. -/
def resume (x : Row) (u v q : Bool) := front (put x u v q) 4

theorem Active.resume (h : Active x a b p ds) (u v q : Bool) (k : Nat) :
    Active (packet (HeadMux.resume x u v q) k)
      (writeA (card ds k).a (address (choose u v q) ds k))
      (writeB (card ds k).b (address (choose u v q) ds k))
      (address (choose u v q) ds k) (ds.drop (k+1)) := by
  simpa only [packet,HeadMux.resume,card,List.tail_drop] using
    (((h.edit u v q).consume.run k).send)

theorem Active.clean (h : Active x a b p ds) : HeadMux.resume x a b p = front x 4 := by
  rw [HeadMux.resume,h.stored.same]

/-- Only the selected site affects the next address. A different
address changes both writes. -/
theorem Active.compare (h : Active x a b p ds)
    (u v q u' v' q' : Bool) (k : Nat) :
    let y := packet (HeadMux.resume x u v q) k
    let z := packet (HeadMux.resume x u' v' q') k
    (y 6 ≠ z 6 ↔ choose u v q ≠ choose u' v' q' ∧ pass ds k) ∧
    (y 7 ≠ z 7 ↔ y 6 ≠ z 6) ∧ (y 5 ≠ z 5 ↔ y 6 ≠ z 6) := by
  have e := (h.resume u v q k).stored.read
  have f := (h.resume u' v' q' k).stored.read
  have la (r s t : Bool) : writeA r s ≠ writeA r t ↔ s ≠ t := by decide +revert
  have lb (r s t : Bool) : writeB r s ≠ writeB r t ↔ s ≠ t := by decide +revert
  dsimp only
  rw [e.2,f.2,e.1.1,f.1.1,e.1.2,f.1.2]
  exact ⟨signals _ _ _ _,la _ _ _,lb _ _ _⟩

theorem Active.forever (h : Active x a b p [])
    (u v q : Bool) (k : Nat) :
    (packet (HeadMux.resume x u v q) k 6 ≠ packet (front x 4) k 6 ↔
      choose u v q ≠ choose a b p) := by
  have c := (h.compare u v q a b p k).1
  have e : pass [] k := by
    intro i _
    simp [card,current,Card.a,Card.b]
  simpa only [h.clean,e,and_true] using c

def origin (n : Nat) : Int := -12-8*n

/-- Replace A, B and the address at sites j+7, j+5, j+6. -/
def install (x : Row) (j : Int) (u v q : Bool) : Row :=
  atSite (put (atSite x j) u v q) (-j)

theorem install_at (x : Row) (j : Int) (u v q : Bool) :
    atSite (install x j u v q) j = put (atSite x j) u v q := by
  funext i
  rw [install,atSite,atSite,show -j+(j+i)=i by omega]

theorem change_A (x : Row) (j : Int) (u : Bool) (i : Int) :
    install x j u (x (j+5)) (x (j+6)) i =
      if i=j+7 then u else x i := by
  simp only [install,atSite,put,show -j+i=7 ↔ i=j+7 by omega,
    show -j+i=5 ↔ i=j+5 by omega,show -j+i=6 ↔ i=j+6 by omega,
    show j+(-j+i)=i by omega]
  split
  · rfl
  split
  · subst i;rfl
  split
  · subst i;rfl
  rfl

theorem change_B (x : Row) (j : Int) (v : Bool) (i : Int) :
    install x j (x (j+7)) v (x (j+6)) i =
      if i=j+5 then v else x i := by
  simp only [install,atSite,put,show -j+i=7 ↔ i=j+7 by omega,
    show -j+i=5 ↔ i=j+5 by omega,show -j+i=6 ↔ i=j+6 by omega,
    show j+(-j+i)=i by omega]
  split
  · subst i;rw [if_neg (by omega)]
  split
  · rfl
  split
  · subst i;rfl
  rfl

theorem change_p (x : Row) (j : Int) (q : Bool) (i : Int) :
    install x j (x (j+7)) (x (j+5)) q i =
      if i=j+6 then q else x i := by
  simp only [install,atSite,put,show -j+i=7 ↔ i=j+7 by omega,
    show -j+i=5 ↔ i=j+5 by omega,show -j+i=6 ↔ i=j+6 by omega,
    show j+(-j+i)=i by omega]
  split
  · subst i;rw [if_neg (by omega)]
  split
  · subst i;rw [if_neg (by omega)]
  rfl

theorem packet_at (x : Row) (n : Nat) :
    packet x n = atSite (run x (16*n+12)) (origin n) := by
  funext i
  rw [packet,physical,atSite,origin]
  congr 1
  omega

/-- The next observed packet is reached by 16 ordinary forward
ticks after the edit and one more group of 16 for each later card. -/
theorem later (x : Row) (n k : Nat) (u v q : Bool) :
    let y := install x (origin n) u v q
    packet (resume (atSite x (origin n)) u v q) k =
      atSite (run y (16*(k+1))) (origin (n+1+k)) := by
  dsimp only
  rw [resume,←install_at,packet_at]
  let y := install x (origin n) u v q
  have e : front (atSite y (origin n)) 4 =
      atSite (run y 4) (origin n+4) := by
    funext i
    rw [front,shift,atSite]
    congr 1
    omega
  rw [e]
  funext i
  rw [atSite,atSite,shift,←run_add,show 4+(16*k+12)=16*(k+1) by omega]
  congr 1
  unfold origin
  omega

theorem physical_edit (p : Bool) (ds : List Card) (n k : Nat) (u v q : Bool) :
    let y := install (run (seed p ds) (16*n+12)) (origin n) u v q
    let r := address (choose u v q) (ds.drop (n+1)) k
    let d := card (ds.drop (n+1)) k
    Stored (atSite (run y (16*(k+1))) (origin (n+1+k))) (writeA d.a r) (writeB d.b r) r := by
  have h := ((visit p ds n).resume u v q k).stored
  rw [packet_at (seed p ds),later] at h
  exact h

end Rule30.HeadMux
