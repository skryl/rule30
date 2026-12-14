import Rule30.WatchHeadClock

/-!
At a chosen tap the pulse reads and rewrites a completely arbitrary
bit. Every site farther left is unrestricted. All cells strictly to
the right return. At the next visit the input is the previous crossing
output, including for arbitrary choices of the initial bit.

The pulse is a scanner in the spacetime diagram, not a disturbance
travelling upstream to the launch ray. The decision at each crossing
is used locally and at the next crossing of the same address.
-/
namespace Rule30.HeadContact.Train
open Ruler (frame origin add same front)

variable {e : Train} {i : Nat} {x y : Row}

def Armed (e : Train) (i : Nat) (x : Row) : Prop :=
  ∀ j>e.ray i, x j=e.seed j

def duration (e : Train) (i : Nat) := (e.distance i+1)/2

theorem timely (e : Train) (i : Nat) :
    0<e.duration i ∧ e.duration i≤e.spacing i ∧ e.distance i/2<e.spacing i := by
  obtain ⟨a,b⟩ := e.bounds i
  unfold duration
  omega

theorem armed (e : Train) (i m : Nat) : e.Armed i (e.phase (2^i*m)) := by
  intro j hj
  by_cases a : e.site≤j
  · exact e.reset _ j a
  rw [e.clear i m j hj (by omega),e.start.2 _ (by omega)]

theorem Armed.source (h : e.Armed i x) : x e.site=true := by
  have := (e.bounds i).1
  rw [h _ (by unfold ray;omega),e.start.1]

theorem Armed.gap (h : e.Armed i x) : Clear x e.site (e.distance i) := by
  intro j a b
  rw [h j a,e.start.2 j b]

theorem Armed.reaches (h : e.Armed i x) : Reaches x e.site (e.distance i) :=
  (reaches_iff h.source).2 h.gap

theorem Armed.read (h : e.Armed i x) : probe x e.site (e.distance i)=x (e.ray i) :=
  h.gap.read h.source (Nat.lt_of_le_of_lt (Nat.zero_le _) (e.bounds i).1)

theorem Armed.stops (h : e.Armed i x) :
    Stops x e.site (e.distance i) ↔ x (e.ray i)=true := by
  rw [Stops,h.read,and_iff_right h.reaches]

theorem Armed.cross (h : e.Armed i x) :
    frame x (e.duration i) (e.ray i)=(!x (e.ray i)) :=
  h.gap.complement h.source (Nat.lt_of_le_of_lt (Nat.zero_le _) (e.bounds i).1)

/-- The suffix outside the addressed bit returns exactly. -/
theorem Armed.back (h : e.Armed i x) : e.Armed i (frame x (e.spacing i)) := by
  have ref : e.Armed i (frame e.seed (e.spacing i)) := by
    simpa only [Nat.mul_one] using e.armed i 1
  intro j hj
  exact (same (a:=e.ray i+1) (fun k a => h k (by omega)) _ j (by omega)).trans (ref j hj)

/-- The new bit on return is the one physically written at contact.
Both choices of the old bit and all deeper payloads are allowed. -/
theorem Armed.toggle (h : e.Armed i x) :
    frame x (e.spacing i) (e.ray i)=(!x (e.ray i)) := by
  have a := (e.bounds i).1
  have lo : e.seed (e.ray i)=false := e.start.2 _ (by unfold ray;omega)
  have hi : frame e.seed (e.spacing i) (e.ray i)=true := by
    simpa only [Nat.mul_one,phase,spacing] using e.value i 1
  cases b : x (e.ray i)
  · have g : ∀ j≥e.ray i, x j=e.seed j := by
      intro j hj
      by_cases eq : j=e.ray i
      · rw [eq,b,lo]
      exact h _ (by omega)
    exact (same g _ _ (Int.le_refl _)).trans hi
  have d : Rightmost x e.seed (e.ray i) := ⟨by rw [b,lo];decide,h⟩
  have ne := (front d (e.spacing i)).1
  rw [hi] at ne
  exact Bool.eq_false_iff.mpr ne

theorem Armed.cycle (h : e.Armed i x) :
    e.Armed i (frame x (e.spacing i)) ∧
    probe (frame x (e.spacing i)) e.site (e.distance i)=write x e.site (e.distance i) ∧
    write x e.site (e.distance i)=(!probe x e.site (e.distance i)) := by
  have w : write x e.site (e.distance i)=(!x (e.ray i)) := h.cross
  exact ⟨h.back,by rw [h.back.read,h.toggle,w],by rw [h.read,w]⟩

theorem Armed.always (h : e.Armed i x) (m : Nat) :
    e.Armed i (frame x (e.spacing i*m)) := by
  induction m with
  | zero => rwa [Nat.mul_zero,origin]
  | succ m ih => rw [Nat.mul_succ,add];exact ih.back

/-- The readout alternates forever, starting with the supplied bit. -/
theorem Armed.forever (h : e.Armed i x) (m : Nat) :
    probe (frame x (e.spacing i*m)) e.site (e.distance i)=
      (x (e.ray i) ^^ decide (m%2=1)) := by
  rw [(h.always m).read]
  induction m with
  | zero => simp [origin]
  | succ m ih =>
    rw [Nat.mul_succ,add,(h.always m).toggle,ih]
    by_cases a : m%2=0
    · simp [a,show (m+1)%2=1 by omega]
    simp [show m%2=1 by omega,show (m+1)%2=0 by omega]

/-- The path from the write to the next read transmits either input
unchanged. Even replacing *all* cells at or left of the crossing by
arbitrary data is harmless to this transmission theorem. This is a
local dependency statement. The ordinary cycle needs no replacement. -/
theorem Armed.transfer (h : e.Armed i x)
    (sameRight : ∀ j>e.ray i, y j=frame x (e.duration i) j) :
    let z := frame y (e.spacing i-e.duration i)
    e.Armed i z ∧ probe z e.site (e.distance i)=y (e.ray i) := by
  let t := e.spacing i-e.duration i
  let z := frame y t
  let ref := frame x (e.duration i)
  have a : frame ref t=frame x (e.spacing i) := by
    unfold ref t
    rw [←add,Nat.add_sub_of_le (e.timely i).2.1]
  have b : frame ref t (e.ray i)=ref (e.ray i) := by
    rw [a,h.toggle];exact h.cross.symm
  have ready : e.Armed i z := by
    intro j hj
    have g := same (x:=y) (y:=ref) (a:=e.ray i+1) (fun k hk => sameRight k (by omega))
      t j (by omega)
    rw [a] at g
    exact g.trans (h.back j hj)
  change e.Armed i z ∧ probe z e.site (e.distance i)=_
  refine ⟨ready,?_⟩
  rw [ready.read]
  by_cases eq : y (e.ray i)=ref (e.ray i)
  · have g : ∀ j≥e.ray i, y j=ref j := by
      intro j hj
      by_cases q : j=e.ray i
      · rwa [q]
      exact sameRight j (by omega)
    exact (same g t _ (Int.le_refl _)).trans (b.trans eq.symm)
  have d : Rightmost y ref (e.ray i) := ⟨eq,sameRight⟩
  have ne := (front d t).1
  rw [b] at ne
  exact (show ∀ a b c : Bool, a≠b → c≠b → c=a by decide) _ _ _ eq ne

/-- The currently unused raw payload evolves, but every finite prefix
can be recovered by a fixed power of the same return map. No assumption
about the payload or its length is used. -/
theorem Armed.recover (h : e.Armed i x) (w : Nat) (m : Nat) (a : m≤2^w)
    (j : Int) (hj : e.ray i-↑w<j) :
    frame (frame x (e.spacing i*m)) (e.spacing i*(2^w-m)) j=x j := by
  have g : ∀ k<0, Cascade.frame x (e.ray i) (0+e.spacing i) k=
      Cascade.frame x (e.ray i) 0 k := by
    intro k hk
    have eq := (h.back (e.ray i-k) (by omega)).trans (h (e.ray i-k) (by omega)).symm
    simpa [Cascade.frame,frame,run,show e.ray i-k+↑(e.spacing i)=e.ray i+↑(e.spacing i)-k
      by omega] using eq
  have p := Cascade.repeat_from_tail x _ _ _ g w 0 (e.ray i-j) (by omega)
  rw [←add,←Nat.mul_add,Nat.add_sub_of_le a]
  rw [Nat.zero_add,Nat.zero_add,Cascade.frame,Cascade.frame,
    show e.ray i+↑(e.spacing i*2^w:Nat)-(e.ray i-j)=j+↑(e.spacing i*2^w:Nat) by omega,
    show e.ray i+↑(0:Nat)-(e.ray i-j)=j by omega] at p
  exact p

end Rule30.HeadContact.Train
