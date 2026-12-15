import Rule30.QuickLibraryPaceNear

/-!
A pulse translates twelve sites to the west per 36 ticks. Stop
counting at the detector, or exhaust the track at least four tiles
short of it. The bottom two rays keep their clock in either case.
-/
namespace Rule30.Quick.Seven.Library.Braid.Pace
open Packet

structure Wave (x : Row) (j : Int) (n : Nat) : Prop where
  tag : Has x j 10 pulse
  bed : Bed x j 11 (track n)

variable {x : Row} {j : Int} {r k n : Nat}

theorem Wave.advance (h : Wave x j (n+1)) :
    Wave (run x 36) (j-12) n ∧ Guard x (j-48) 11 36 ∧ Guard x (j-48*↑(n+1:Nat)) 11 36 := by
  have bed := h.bed
  rw [track_cons] at bed
  have one : Bed x j 11 [.cue] := by rw [Bed];exact ⟨bed.head,trivial⟩
  obtain ⟨next,clock⟩ := cue.pass one h.tag
  have rest : Bed x (j-48) 11 (track n) := bed.tail
  rw [show (↑(span [Tile.cue]):Int)=48 by rfl] at clock next
  have moved := (rest.after clock).phase (q:=11) (by decide)
  have endClock := rest.guard clock
  rw [track_width,show j-48-↑(48*n:Nat)=j-48*↑(n+1:Nat) by omega] at endClock
  rw [show j-48+↑(36:Nat)=j-12 by omega] at moved next
  exact ⟨⟨next,moved⟩,clock,endClock⟩

theorem Wave.quiet (h : Wave x j (n+1)) (a : j=12*↑(r+1:Nat)) (space : 0<n ∨ 4≤r)
    (t : Nat) (ht : t<36) (covered : j-48*↑(n+1:Nat)+↑t≤0) :
    ¬marker.fires (run x t) := by
  by_cases far : 60≤j
  · have bed := h.bed
    rw [track_cons] at bed
    have tail : Bed x (j-48) 11 (track n) := bed.tail
    exact still (tail.after (guard_prefix h.advance.2.1 (Nat.le_of_lt ht))) (by omega) (by omega)
  cases n with
  | zero => omega
  | succ n => exact near h.bed h.tag a (by omega) (by omega) t ht

theorem Wave.travel (h : Wave x j (n+k)) (a : j=12*↑(r+k:Nat)) (space : 0<n ∨ 4≤r) :
    Wave (run x (36*k)) (12*↑r) n ∧
    Guard x (j-48*↑(n+k:Nat)) 11 (36*k) ∧
    ∀ t<36*k, j-48*↑(n+k:Nat)+↑t≤0 → ¬marker.fires (run x t) := by
  induction k generalizing x j with
  | zero =>
    rw [Nat.add_zero] at h a
    subst j
    exact ⟨h,fun _ ht => by omega,fun _ ht => by omega⟩
  | succ k ih =>
    obtain ⟨next,_,clock⟩ := h.advance
    obtain ⟨finish,bottom,silent⟩ := ih next (by omega)
    rw [show j-12-48*↑(n+k:Nat)=j-48*↑(n+(k+1):Nat)+↑(36:Nat) by omega] at bottom
    rw [show 36*(k+1)=36+36*k by omega,run_add]
    refine ⟨finish,clock.concat (bottom.phase (by decide)),?_⟩
    intro t ht covered
    by_cases b : t<36
    · exact h.quiet (n:=n+k) (r:=r+k) a (by omega) t b covered
    have u := silent (t-36) (by omega) (by omega)
    rwa [←run_add,show 36+(t-36)=t by omega] at u

end Rule30.Quick.Seven.Library.Braid.Pace
