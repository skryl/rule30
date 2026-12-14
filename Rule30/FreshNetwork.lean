import Rule30.FreshArrival

/-!
A complete path on one orbit, from the old end digit to a newly
reached register cell and thence to the subsequent physical target
updates. A diagnostic restoring just that first write changes a
target update in every two consecutive later bursts.
-/
namespace Rule30.Rotor.Fresh
open Ruler Diagonal Retain

/-- The actual bit changes on the three early targets and two later
targets. Reads here compare the before and after values, so a previous
difference in a target's contents cannot by itself signal a change. -/
def updates (y : Row) (j : Int) :=
  (y (j-1) ^^ frame y 80 (j-1), y (j-2) ^^ frame y 80 (j-2), output y j,
   frame y 6435 (j-2) ^^ frame y 6515 (j-2),frame y 6435 (j-3) ^^ frame y 6515 (j-3))

variable {x y z : Row} {j c : Int} {n k i base p t m : Nat} {s : Slot}

theorem updates_low (r : Intake y j) :
    (updates y j).1=(!y j) := by
  have q := congrArg Triple.low r.1
  simp only [reg,Triple.read] at q
  simp [updates,q]

theorem updates_high (r : Use y j) :
    (updates y j).2.2.2.2=dispatch y j := by
  rw [Bool.eq_iff_iff,← r.high]
  simp only [updates,writeHigh]
  exact (show ∀ a b : Bool, (a ^^ b)=true ↔ b≠a by decide) (frame y 6435 (j-3)) (frame y 6515 (j-3))

/-- On high-address bursts all three register inputs, one at a
time, independently influence the physical changes. -/
theorem sensitive (h : Station x j p s) (link : Port x j s)
    (e : Above y (frame x s.get) j) (u : Rightmost z y c)
    (lo : j-2≤c) (hi : c≤j) (mode : y j=true) : updates y j≠updates z j := by
  have ez : Above z (frame x s.get) j := fun i l => (u.2 _ (by omega)).trans (e _ l)
  have a := use h link e
  have b := use h link ez
  intro q
  rcases show c=j ∨ c=j-1 ∨ c=j-2 by omega with rfl|rfl|rfl
  · have f := congrArg Prod.fst q
    rw [updates_low (h.take e).1,updates_low (h.take ez).1] at f
    exact u.1 (by simpa using f.symm)
  · have f := congrArg (fun v => v.2.2.2.2) q
    dsimp only at f
    rw [updates_high a,updates_high b] at f
    exact (a.reverse b u).2.1 f
  exact ((a.high_bit b u).2.mp mode) (congrArg (fun v => v.2.2.1) q)

def effect (j c : Int) (t n : Nat) :=
  updates (frame start n) j≠updates (alternate start c t n) j

/-- Only the bit at j, j-1 or j-2 on the row of the first
arrival is restored. No resets intervene in either subsequent orbit. -/
theorem two_visits (h : Station (frame start base) j p s)
    (link : Port (frame start base) j s) (q : First start c t)
    (lo : j-2≤c) (hi : c≤j) (m : Nat) (late : t≤m) :
    effect j c t (visitAt base p s m) ∨
    effect j c t (visitAt base p s (m+1)) := by
  have pick (r : Nat) (e : m≤r)
      (mode : frame start (visitAt base p s r) j=true) :
      effect j c t (visitAt base p s r) := by
    have l : t≤visitAt base p s r := by
      have := h.enough
      have := Nat.mul_le_mul_right r (show 1≤p by omega)
      unfold visitAt;omega
    exact sensitive h link (visit h r) (q.persistent l) lo hi mode
  cases u : frame start (visitAt base p s m) j
  · exact .inr (pick _ (by omega) (by rw [alternating h,u];rfl))
  exact .inl (pick _ (by omega) u)

structure Path (base : Nat) (s : Slot) (d i n k r : Nat) (c : Int) : Prop where
  depth : d≤i ∧ atSite i< -(d:Int)
  station : Station (frame start base) (atSite i) (2^i) s
  port : Port (frame start base) (atSite i) s
  crossing : Cross n k
  source : d≤r ∧ r≤k ∧ (word n).length=r+1 ∧ pairAt start n r≠ref n r
  sent : ∀ a, r≤a → a≤k → FreshAt start n a
  location : c= -2*↑(k+1:Nat)-1 ∨ c= -2*↑(k+1:Nat)
  register : atSite i-2≤c ∧ c≤atSite i
  received : First start c (arrival n k)

/-- A single row, one pair of phases, unbounded old word lengths
and new cells that all feed an indefinitely reusable selector. -/
theorem network : ∃ base s, ∀ d : Nat, ∃ i n k r c, Path base s d i n k r c := by
  obtain ⟨base,s,z⟩ := Retain.network
  refine ⟨base,s,?_⟩
  intro d
  obtain ⟨i,a,j,h,l⟩ := z (2*(d+3706)+4)
  let k := ((1-atSite i)/2).toNat-1
  obtain ⟨n,e⟩ := cross k
  obtain ⟨r,b,u,f,q,_,_⟩ := e.chain d (by unfold k;omega)
  have sent (m : Nat) (lo : r≤m) (hi : m≤k) : FreshAt start n m := by
    refine ⟨fun x g => (physical _).tail _ (by omega),?_⟩
    by_cases p : m=k
    · rw [p];exact e.active.2
    exact e.pass (by omega) (by omega)
  have pack (c : Int) (pos : c= -2*↑(k+1:Nat)-1 ∨ c= -2*↑(k+1:Nat))
      (on : First start c (arrival n k)) : Path base s d i n k r c :=
    ⟨⟨by omega,by omega⟩,h,l,e,⟨b,u,f,q⟩,sent,pos,by unfold k at pos;omega,on⟩
  rcases e.fresh with p|p
  · exact ⟨i,n,k,r,_,pack _ (.inl rfl) p⟩
  exact ⟨i,n,k,r,_,pack _ (.inr rfl) p⟩

/-- Removing one actual first change affects at least one target
update in every consecutive pair of sufficiently late bursts. -/
theorem Path.used {d r : Nat} (a : Path base s d i n k r c)
    (m : Nat) (late : arrival n k≤m) :
    effect (atSite i) c (arrival n k) (visitAt base (2^i) s m) ∨
    effect (atSite i) c (arrival n k) (visitAt base (2^i) s (m+1)) :=
  two_visits a.station a.port a.received a.register.1 a.register.2 m late

end Rule30.Rotor.Fresh
