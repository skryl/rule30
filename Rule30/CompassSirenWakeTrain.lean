import Rule30.CompassSirenWakeClock

/-!
A mark produces arbitrarily late trains on one and the same
unmodified Rule 30 orbit. On each completed flag the outgoing
pulse test fires on exactly the second of its four launches.
The qualification of a launch uses the original Queue events.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Siren.Wake

open Ruler (frame)
open Queue (panel)
open Pulse (Word)
open Plan (Target)
open CTS (initial next)

theorem state {p : CTS.Program} {c : CTS.Config p} {x : Row} (h : Queue.State c x) :
    Send (panel p).P x ↔ ∃ z, c.tape=true::true::z := by
  obtain ⟨j,_,rfl⟩ := h
  exact signal p j _

variable (p : Target) (w : Word)

def Out (t : Nat) := Send (panel (target p).prog).P (frame (input p w) t)

theorem qualified {m t : Nat} (h : At p w m t) :
    Out p w t ↔ ∃ z, (after (start p w) m).tape=true::true::z :=
  state (sound (ready p w) h).2

theorem qualifiedPair (m t : Nat) : At p w m t ∧ Out p w t ↔ PairAt p w m t := by
  apply and_congr_right
  intro h
  exact (qualified p w h).trans (pair (sound (ready p w) h).2).symm

theorem priorMark {m t : Nat} (h : At p w m t) (a : Out p w t) :
    ∃ i, 4*i<m ∧ p.marked (after (initial p.prog w) i) := by
  have u := (qualifiedPair p w m t).mp ⟨h,a⟩
  exact (visit p w _ _ h).mp (fromPair p w _ _ u).2

theorem detects : Halts next p.marked (initial p.prog w) ↔
    ∃ m t, At p w m t ∧ Out p w t := by
  simp only [qualifiedPair,detectsPair]

private theorem splitTrain {n k : Nat} (h : k<n) :
    train n=train k++none::train (n-k-1) := by
  induction k generalizing n with
  | zero => rw [show n=n-1+1 by omega,more];simp [train]
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n => rw [more,more,List.cons_append,ih (by omega),Nat.succ_sub_succ_eq_sub]

theorem packetTest (j : Nat) (u : Tape) {r : Nat} (a : r<4) :
    let v := (after (packet p j (none::u)) r).tape
    v≠[] ∧ ((∃ z, v=true::true::z) ↔ r=1) := by
  rcases (show r=0 ∨ r=1 ∨ r=2 ∨ r=3 by omega) with rfl|rfl|rfl|rfl
  · change false::true::true::false::render u≠[] ∧
        ((∃ z, false::true::true::false::render u=true::true::z) ↔ 0=1)
    simp
  · rw [Siren.pulse];simp [Seal.state]
  · rw [duplicate];simp [Seal.state]
  · rw [twice];simp [Seal.state]

def Train (m n : Nat) := ∀ k<n, ∀ r<4,
  ∃ t≥m+4*k+r, At p w (m+4*k+r) t ∧ (Out p w t ↔ r=1)

theorem burst {m n : Nat} (g : AtFront p w m n) : Train p w m n := by
  obtain ⟨j,v,e⟩ := g
  intro k hk r hr
  have a : (after (start p w) (m+4*k+r)).tape≠[] ∧
      ((∃ z, (after (start p w) (m+4*k+r)).tape=true::true::z) ↔ r=1) := by
    rw [add _ (m+4*k),add _ m,e,splitTrain hk,List.append_assoc,expand]
    exact packetTest p _ _ hr
  obtain ⟨t,h⟩ := complete (ready p w) a.1
  exact ⟨t,(sound (ready p w) h).1,h,(qualified p w h).trans a.2⟩

theorem repeated (h : Halts next p.marked (initial p.prog w)) (n : Nat) :
    ∃ m≥4*n, Train p w m (2^n) := by
  obtain ⟨m,l,g⟩ := growth p w h n
  exact ⟨m,l,burst p w g⟩

theorem unbounded : Halts next p.marked (initial p.prog w) ↔
    ∀ n, ∃ m≥4*n, Train p w m (2^n) := by
  refine ⟨repeated p w,fun f => (detects p w).mpr ?_⟩
  obtain ⟨m,_,g⟩ := f 0
  obtain ⟨t,_,a,e⟩ := g 0 (by decide) 1 (by decide)
  exact ⟨_,_,a,e.mpr rfl⟩

end Rule30.Rotor.Front.Pair.Compass.Siren.Wake
