import Rule30.TagRelayApexPinRetryBroadcast
import Rule30.TagRelayApexPeriod

/-! The direct broadcast uses one common pair of periodic exteriors
for every source label, every receiver distance and every drop. -/
namespace Rule30.TagRelay.Apex.Pin.Retry.Broadcast
open HiddenTile.Fir (view view_run)
open HiddenTile.Birch (Exterior Returns)
open HiddenTile.Holly.Home.Sixteen (Nibble install installedPatch place)

theorem repeating : Echo.Repeats (Serial.program relay) 5 := by
  intro n
  unfold Serial.program Serial.task
  rw [Nat.add_comm,repeats]

theorem period : Stream.clock (Serial.program relay) 5=2709795 := by
  rw [Stream.clock_eq,Serial.clock]

theorem returns (i : Nibble) :
    Returns (view (Wire.receiver i) (-1)) 645958 2709795 := by
  have g := Wire.connected i
  have a := repeating.ready g
  rw [period] at a
  intro j l
  rw [view_run,view_run,run_add,view,view]
  exact (a.base _ (by omega)).trans (g.base _ (by omega)).symm

theorem exterior :
    ∃a p,0<p ∧ a+p≤1+2^(2*(645958+2709795)) ∧ Exterior Live.west a p := by
  obtain ⟨a,p,l,u,s⟩ := (returns 0).exterior (by decide)
  refine ⟨a+1,p,l,?_,?_⟩
  · rw [show a+1+p=1+(a+p) by omega]
    exact Nat.add_le_add_left u 1
  intro k
  have h := s k
  rw [view,view,(Wire.ready _).base _ (by omega),(Wire.ready _).base _ (by omega),
    show (-1:Int)+(-1-↑(a+k+p))= -1-↑(a+1+k+p) by omega,
    show (-1:Int)+(-1-↑(a+k))= -1-↑(a+1+k) by omega] at h
  exact h

theorem encoded {a p : Nat} (l : 0<p) (e : Exterior Live.west a p) (i : Nibble) :
    (install Live.west Tag.choose a p l).row (Tag.tape i)=Wire.receiver i := by
  funext k
  by_cases neg : k<0
  · exact ((installedPatch Tag.choose l e (Tag.tape i)).base k neg).trans
      ((Wire.ready i).base _ neg).symm
  rw [Encoding.row]
  simp only [install,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
  rw [if_neg (by omega),Wire.receiver]
  by_cases hi : 37<k
  · rw [dif_neg (by omega),if_pos hi,Period.read]
    simp
  rw [dif_pos (by omega),if_neg hi,if_neg (by omega),Tag.choose_tape,Live.board,place,
    if_neg neg,show (k- -↑a).toNat-a=k.toNat by omega]

/-- The unedited initial board is independent of count. Existence
of the common period is sufficient for this encoder statement. -/
theorem encoding : ∃e : Encoding,∀i : Nibble,e.row (Tag.tape i)=Wire.receiver i := by
  obtain ⟨a,p,h,_,s⟩ := exterior
  exact ⟨install Live.west Tag.choose a p h,encoded h s⟩

theorem physical : ∃e : Encoding,∀i : Nibble,∀count n : Nat,n<count →
    (run (e.row (Tag.tape i)) (delay count+Wire.date (5*(n+1)+4)) (site count)=true ↔
      Live.Halts i) := by
  obtain ⟨e,w⟩ := encoding
  refine ⟨e,fun i count n l => ?_⟩
  rw [w]
  exact (accepts i count n l).2

end Rule30.TagRelay.Apex.Pin.Retry.Broadcast
