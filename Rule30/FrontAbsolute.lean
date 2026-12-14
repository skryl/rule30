import Rule30.FrontMotion

/-!
Every absolute site from −518 leftward is reached at a common
arrival time for all eight layouts. Up to that instant, that
stationary half-line is untouched stock on all eight orbits.
-/
namespace Rule30.Rotor.Front.Gate
open Ruler

private def safeAt (k x y : Nat) : Nat → Bool
  | 0 => true
  | n+1 => if LowEq x y k then safeAt (k-1) (E x) (E y) n else false

private theorem prior {k x y n : Nat} (q : safeAt k x y n=true) (t : Nat) (l : t<n) :
    LowEq (evolve x t) (evolve y t) (k-t) := by
  induction n generalizing x y k t with
  | zero => omega
  | succ n ih =>
    rw [safeAt] at q
    split at q
    next h =>
      cases t with
      | zero => exact h
      | succ t =>
        rw [evolve,evolve,show k-(t+1)=k-1-t by omega]
        exact ih q _ (by omega)
    contradiction

set_option maxRecDepth 25000 in
set_option maxHeartbeats 18000000 in
private theorem tested (m x y : Bool) :
    safeAt 4233 (data m x y) (evolve pairStock 9) 1941=true := by
  cases m <;> cases x <;> cases y <;> decide +kernel

theorem quiet (m x y : Bool) (t : Nat) (e : t<1941) (j : Int) (l : j≤ -518) :
    run (seed m x y) t j=run (frame ground 9) t j := by
  have goal : frame (seed m x y) t (j-t)=frame ground (9+t) (j-t) := by
    by_cases low : j-t< -4750
    · exact initial m x y e _ (by omega)
    let i := (j-t+4750).toNat
    have q := (prior (tested m x y) t e).read i (by unfold i;omega)
    rw [← evolve_add,← ground_read _ (by omega) _ (by unfold i;omega),
      ← (packed_input _ _ _).after _ _,show -4750+↑i=j-t by unfold i;omega] at q
    exact q
  rw [add,frame,frame,Int.sub_add_cancel] at goal
  exact goal

def Arrival (p : Int) (t : Nat) :=
  1941≤t ∧ edge t=p ∧ ∀ s<t, 1941≤s → p<edge s

theorem at_edge (m x y : Bool) {p : Int} {t : Nat} (h : Arrival p t) :
    (run (seed m x y) t p ^^ run (frame ground 9) t p)=result m x y := by
  rw [← h.2.1];exact observe m x y h.1

theorem before (m x y : Bool) {p : Int} {t : Nat} (far : p≤ -518)
    (h : Arrival p t) (s : Nat) (l : s<t) (j : Int) (e : j≤p) :
    run (seed m x y) s j=run (frame ground 9) s j := by
  by_cases lo : s<1941
  · exact quiet m x y s lo j (by omega)
  apply (moving m x y (t:=s) (by omega)).2
  have a := h.2.2 s l (by omega)
  unfold location offset;split <;> omega

theorem edge_date (n : Nat) : edge (date n)= -513-96*(n:Int) := by
  unfold edge date distance
  rw [show (1941+390*n+9-1950)%390=0 by omega,anchor]
  omega

theorem reaches (p : Int) (far : p≤ -518) :
    ∃ t, t≤1941+390*(-p).toNat ∧ Arrival p t := by
  let n := (-p).toNat
  let probe (s : Nat) := decide (1941≤s ∧ edge s≤p)
  let t := Odometer.first probe (date n)
  obtain ⟨a,b,c⟩ := Odometer.first_spec probe (date n)
  have h : 1941≤t ∧ edge t≤p := by
    by_cases e : probe t=true
    · simpa [probe] using e
    have endp : t=date n := c (by cases q : probe t <;> simp_all)
    rw [endp,edge_date]
    unfold date n;omega
  have z (s : Nat) (l : s<t) (s0 : 1941≤s) : p<edge s := by
    have e : ¬(1941≤s ∧ edge s≤p) := by
      simpa [probe,Odometer.blank] using b s l
    omega
  refine ⟨t,a,h.1,?_,z⟩
  by_cases lo : edge t<p
  · have prior (i : Int) (l : i≤p) : run (seed true false false) (t-1) i=
        run (frame ground 9) (t-1) i := by
      by_cases e : t-1<1941
      · exact quiet _ _ _ _ e _ (by omega)
      have u := z (t-1) (by omega) (by omega)
      apply (moving true false false (t:=t-1) (by omega)).2
      change i<edge (t-1)+0
      omega
    have ne := (moving true false false h.1).1
    change run (seed true false false) t (edge t+0)≠run (frame ground 9) t (edge t+0) at ne
    rw [Int.add_zero] at ne
    have eq : run (seed true false false) ((t-1)+1) (edge t)=
        run (frame ground 9) ((t-1)+1) (edge t) := by
      rw [run,run,Rule30.step,Rule30.step,prior _ (by omega),prior _ (by omega),prior _ (by omega)]
    rw [show t-1+1=t by omega] at eq
    exact False.elim (ne eq)
  omega

def stamp (n : Nat) := 1990+390*n

def target (n : Nat) := -522-96*(n:Int)

private theorem limits : depth 49=2512 ∧
    ∀ r : Fin 390, depth r.val≤2554+r.val ∧ (r.val<49 → depth r.val<2463+r.val) := by
  decide +kernel

theorem schedule (n : Nat) : Arrival (target n) (stamp n) := by
  refine ⟨by unfold stamp;omega,?_,?_⟩
  · unfold edge distance stamp target
    rw [show (1990+390*n+9-1950)%390=49 by omega,limits.1]
    omega
  intro s l h
  let r := (s+9-1950)%390
  obtain ⟨a,b⟩ := limits.2 ⟨r,by unfold r;omega⟩
  dsimp only at a b
  unfold stamp at l
  unfold target edge distance
  unfold r at a b
  omega

set_option maxRecDepth 18000 in
set_option maxHeartbeats 9000000 in
private theorem off : frame ground 1999 (-2512)=false := by
  rw [show frame ground 1999 (-2512)=_ from ground_read 1999 (by decide) 2238 (by decide)]
  decide +kernel

theorem zero (n : Nat) : run (frame ground 9) (stamp n) (target n)=false := by
  have h := reference n 1999 (-2512)
  rw [← show 9+stamp n=1999+390*n by unfold stamp;omega,add,frame,
    show -2512-486*↑n+↑(stamp n)=target n by unfold stamp target;omega] at h
  exact h.trans off

/-- The literal answer at a previously untouched stationary site.
Every earlier row on this half-line is background, for all four input
assignments and both layouts. -/
theorem new_site (m x y : Bool) (n : Nat) :
    run (seed m x y) (1990+390*n) (-522-96*(n:Int))=result m x y ∧
    ∀ s<1990+390*n, ∀ j≤ -522-96*(n:Int),
      run (seed m x y) s j=run (frame ground 9) s j := by
  have q := at_edge m x y (schedule n)
  rw [zero,Bool.xor_false] at q
  exact ⟨q,before m x y (by omega) (schedule n)⟩

end Rule30.Rotor.Front.Gate
