import Rule30.ForwardSliceTrial

/-!
The direct walk requires at most three known dates per depth. Their
order within each block can be fixed before the first of them is
seen. Earlier blocks need never be revisited. At site zero the
same trial uses just the column prefix for the requested depth.
-/
namespace Rule30.ForwardSlice
open Rotor.Front.Pair.Compass
open Pulse (Word)
open CTS (Program)

def times (r : Device) (s : Stage) (k : Nat) :=
  ((requests r s).map (slot k)).mergeSort (fun i j => decide (i≤j))

theorem increasing (r : Device) (s : Stage) (k : Nat) :
    (times r s k).Pairwise (· ≤ ·) := by
  have h := List.sorted_mergeSort (le:=fun i j : Nat => decide (i≤j))
    (by intro i j k; simp;omega) (by intro i j; simp;omega) ((requests r s).map (slot k))
  simpa [times] using h

theorem count (r : Device) (s : Stage) (k : Nat) : (times r s k).length≤3 := by
  rw [times,List.length_mergeSort,List.length_map]
  exact three r s

theorem interval {r : Device} {s : Stage} {k t : Nat} (g : t∈times r s k) :
    span k≤t ∧ t<span (k+1) := by
  rw [times,List.mem_mergeSort] at g
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp g
  exact block k a

theorem ordered {r : Device} {s z : Stage} {k l t u : Nat} (h : k<l)
    (a : t∈times r s k) (b : u∈times r z l) : t<u := by
  rw [times,List.mem_mergeSort] at a b
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp a
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp b
  exact order h i j

def itinerary (r : Device) (y : Lane) (m : Option Nat) : Stage → Nat → Nat → List Nat
  | _,_,0 => []
  | s,k,n+1 =>
    let z := pulse r (visit y) m k s
    times r s k ++ itinerary r y m z.1 (k+1) n

theorem cost (r : Device) (y : Lane) (m : Option Nat) (s : Stage) (k n : Nat) :
    (itinerary r y m s k n).length≤3*n := by
  induction n generalizing s k with
  | zero => simp [itinerary]
  | succ n ih =>
    rw [itinerary,List.length_append]
    exact Nat.le_trans (Nat.add_le_add (count ..) (ih _ _)) (by omega)

theorem enough (r : Device) (y z : Lane) (m : Option Nat) (s : Stage) (k n : Nat)
    (h : ∀ t∈itinerary r y m s k n, y t=z t) :
    scan r (visit y) m s k n=scan r (visit z) m s k n ∧
    itinerary r y m s k n=itinerary r z m s k n := by
  induction n generalizing s k with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [itinerary] at h
    let p := pulse r (visit y) m k s
    have e := localPulse r (visit y) (visit z) m k s (by
      intro t u
      exact h (slot k t) (List.mem_append_left _ (by
        rw [times,List.mem_mergeSort]
        exact List.mem_map.mpr ⟨t,u,rfl⟩)))
    obtain ⟨a,b⟩ := ih p.1 (k+1) (fun t g => h t (List.mem_append_right _ g))
    rw [scan,scan,itinerary,itinerary,←e,a,b]
    exact ⟨rfl,rfl⟩

theorem scanPrefix {r : Device} {f g : Source} {s : Stage} {m : Option Nat} {k n : Nat}
    (h : ∀ i, k≤i → i<k+n → f i=g i) :
    scan r f m s k n=scan r g m s k n := by
  induction n generalizing k s with
  | zero => rfl
  | succ n ih =>
    have a : pulse r f m k s=pulse r g m k s :=
      localPulse _ _ _ _ _ _ (by intro t _;rw [h k (by omega) (by omega)])
    rw [scan,scan,a,ih (fun i l r => h i (by omega) (by omega))]

theorem trialPrefix {f g : Source} {size d n : Nat} {m : Option Nat}
    (a : d≤n) (h : ∀ i≤n, f i=g i) :
    trial size d f m n=trial size d g m n := by
  have z : load size d f=load size d g := by
    unfold load
    congr 1
    apply congrArg List.ofFn
    funext i
    rw [h _ (by omega)]
  rw [trial,trial,z,check,check]
  exact scanPrefix fun i l r => h i (by omega)

theorem siteZero (p : Program) {y z : Lane} (m : Option Nat) (n : Nat)
    (h : ∀ t≤n, y t=z t) :
    let d := (Queue.data p).length
    trial p.size d (read (origin p y)) m (edge p+n)=
      trial p.size d (read (origin p z)) m (edge p+n) := by
  apply trialPrefix (by unfold edge;omega)
  intro i e
  apply causal
  intro j u
  rw [origin,origin]
  split
  · rfl
  exact Prod.ext rfl (h _ (by omega))

end Rule30.ForwardSlice
