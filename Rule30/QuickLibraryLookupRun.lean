import Rule30.QuickLibraryLookupNear

/-!
The pulse crosses every earlier entry independently of the table's
contents. The number of cells left when it reaches the station
determines which physical bit is read.
-/
namespace Rule30.Quick.Seven.Library.Braid.Lookup
open Packet Pace

structure Wave (x : Row) (j : Int) (p : Table) (n : Nat) : Prop where
  tag : Has x j 10 Pace.pulse
  bed : Bed x j 11 (cells p n)

variable {x : Row} {j : Int} {p : Table} {n k : Nat}

theorem Wave.advance (h : Wave x j p (n+1)) :
    Wave (run x 72) (j-24) p n ∧ Guard x (j-96) 11 72 := by
  have bed := h.bed
  rw [cells] at bed
  have one : Bed x j 11 [.cell (p n)] := by rw [Bed];exact ⟨bed.head,trivial⟩
  obtain ⟨next,clock⟩ := (cross (p n)).pass one h.tag
  have rest : Bed x (j-96) 11 (cells p n) := bed.tail
  rw [show (↑(span [Tile.cell (p n)]):Int)=96 by rfl] at clock next
  have moved := (rest.after clock).phase (q:=11) (by decide)
  rw [show j-96+↑(72:Nat)=j-24 by omega] at moved next
  exact ⟨⟨next,moved⟩,clock⟩

theorem Wave.quiet (h : Wave x j p (n+1)) (a : j=24*↑(k+1:Nat)) (le : k<n)
    (t : Nat) (ht : t<72) : ¬Pace.marker.fires (run x t) := by
  by_cases far : 120≤j
  · have bed := h.bed
    rw [cells] at bed
    have tail : Bed x (j-96) 11 (cells p n) := bed.tail
    exact still (tail.after (guard_prefix h.advance.2 (Nat.le_of_lt ht))) (by omega) (by omega)
  cases n with
  | zero => omega
  | succ n => exact near h.bed h.tag a (by omega) (by omega) t ht

theorem Wave.travel (h : Wave x j p (n+1+k)) (a : j=24*↑k) :
    Wave (run x (72*k)) 0 p (n+1) ∧
    ∀ t<72*k, ¬Pace.marker.fires (run x t) := by
  induction k generalizing x j with
  | zero =>
    rw [show j=0 by omega] at h
    exact ⟨h,fun _ ht => by omega⟩
  | succ k ih =>
    obtain ⟨finish,silent⟩ := ih h.advance.1 (by omega)
    rw [show 72*(k+1)=72+72*k by omega,run_add]
    refine ⟨finish,?_⟩
    intro t ht
    by_cases b : t<72
    · exact h.quiet (n:=n+1+k) a (by omega) t b
    have u := silent (t-72) (by omega)
    rwa [←run_add,show 72+(t-72)=t by omega] at u

theorem Wave.gate (h : Wave x 0 p (n+1)) :
    Pace.marker.fires x ∧ run x 1 (-10)=p n ∧
    run x 13 (-1)=(!(p n)) ∧ run x 13 0=p n := by
  have bed := h.bed
  rw [cells] at bed
  exact ⟨(Pace.fires _).mpr h.tag,pulse_read (b:=p n) bed.head h.tag⟩

end Rule30.Quick.Seven.Library.Braid.Lookup
