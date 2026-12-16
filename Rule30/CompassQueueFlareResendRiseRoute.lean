import Rule30.CompassQueueFlareResendRiseChain

/-! Every actual alarm has a finite chain ending at a gate that opened during its first seven visits. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Resend.Rise

open Center (word_bit)
open Center.Reverse (word short)
open Center.Masks (full pre zeroes repeatBlock pre_step repeat_bit zeroes_bit full_bit)
open Port (Rest Waiting doubleLow firstDouble)
set_option Elab.async false
variable {x : Row} {a : Int} {j k n t u : Nat}

def Opens (x : Row) (n : Nat) := ∃ j≤6, opened x (site n) j

def Route (x : Row) (n : Nat) :=
  ∃ k t, Chain x n k t ∧ ∃ j≤6,
    opened (run x t) (site (n+k)) j ∧ ∃ i≥j, data (run x t) (site (n+k)) i

theorem noSignal (h : Rest x (site n)) (q : ¬Opens x n)
    (g : ∃ j≤6,sealedAt x n j) : ¬rings x := by
  obtain ⟨j,l,z⟩ := g
  rintro ⟨i,u⟩
  by_cases e : i<11*j+9
  · have v := stage h (t:=i) (fun r b d => q ⟨r,by omega,d.1⟩)
    exact v.1.quiet (by unfold site;omega) (by unfold site;omega) u
  have v := Rounds.persist z (i-(11*j+9))
  rw [←run_add,Nat.add_sub_of_le (by omega)] at v
  exact v.1.quiet (by unfold gate;omega) (by unfold gate;omega) u

theorem Chain.signal (p : Chain x n k t) : rings x ↔ rings (run x t) := by
  have q := p.clock
  rw [Column.Heartbeat.exact_clock p.source.ready.armed,
    Column.Heartbeat.exact_clock p.rest.ready.armed] at q
  exact ⟨fun r => Classical.byContradiction (fun a => q.mpr a r),
    fun r => Classical.byContradiction (fun a => q.mp a r)⟩

theorem Chain.neutral (p : Chain x n k t) (q : ¬Opens (run x t) (n+k))
    (r : rings x) : Neutral (run x t) (n+k) :=
  fun i l => ⟨fun w => q ⟨i,l,w⟩,
    fun w => noSignal p.rest q ⟨i,l,w⟩ (p.signal.mp r)⟩

theorem indefinite (v : ∀ k, ∃ t,Chain x n k t) :
    Column.Heartbeat.intact x := by
  obtain ⟨_,g⟩ := v 0
  rw [Column.Heartbeat.exact_clock g.source.ready.armed]
  rintro ⟨i,h⟩
  obtain ⟨_,u⟩ := v (i+1)
  have z := u.bounds
  exact u.quiet i (by omega) h

theorem terminal (h : Rest x (site n)) (s : rings x) :
    ∃ k t,Chain x n k t ∧ Opens (run x t) (n+k) := by
  apply Classical.byContradiction
  intro v
  have q : ∀ k,∃ t,Chain x n k t := by
    intro k
    induction k with
    | zero => exact ⟨0,.start h⟩
    | succ k ih =>
      obtain ⟨t,p⟩ := ih
      have f := p.neutral (fun u => v ⟨k,t,p,u⟩) s
      rcases p.later f with r|r <;> exact ⟨_,r⟩
  exact (Column.Heartbeat.exact_clock h.ready.armed).mp (indefinite q) s

theorem route (h : Rest x (site n)) : Column.detects x ↔ Route x n := by
  rw [Column.equivalence h.ready.armed]
  constructor
  · intro r
    obtain ⟨k,t,p,j,l,g⟩ := terminal h r
    obtain ⟨i,m,d⟩ := p.rest.exact.mp (p.signal.mp r)
    refine ⟨k,t,p,?_⟩
    by_cases w : j≤i
    · exact ⟨j,l,g,i,w,d⟩
    exact ⟨i,by omega,m,i,by omega,d⟩
  rintro ⟨k,t,p,j,_,g,i,l,d⟩
  apply p.signal.mpr
  rw [p.rest.exact]
  apply Classical.byContradiction
  intro z
  exact z ⟨i,stays p.rest g l (fun u _ v => z ⟨u,v⟩),d⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Resend.Rise
