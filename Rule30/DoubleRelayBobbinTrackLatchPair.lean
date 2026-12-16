import Rule30.DoubleRelayBobbinTrackLatchReader

/-! A small example independent of the large compiler layout. The
two five-letter inputs differ only at the middle letter. With the same
table, one recurs unchanged while the other reaches the latch. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Pair
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxRecDepth 2048

def payload : Word := [false,true,false]
def word (b : Bool) : Word := [false,false,b,false,false]
def bits (b : Bool) := read payload (word b)

theorem live :
    iterateSource CTS.next (initial payload (word true)) 184=initial payload (word true) := by
  have e := (machine payload).reached (false,word true) 2
  exact e

theorem latched :
    iterateSource CTS.next (initial payload (word false)) 200=seed payload := by
  have e := (machine payload).reached (false,word false) 3
  exact e

theorem wide (k : Nat) :
    2≤((machine payload).state (false,word true) k).2.length := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 => exact (by decide)
    | 1 => exact (by decide)
    | k+2 =>
      rw [Nat.add_comm,Weave.Machine.advance]
      exact ih k (by omega)

theorem silent (retry : Nat → Nat) (keep : Nat → Bool) (j : Nat) :
    ¬Alarm (report (bits true retry) keep) j := by
  intro h
  have r := (report_alarm _ _ _).mp h
  exact quiet payload (false,word true) wide j ((physical_alarm _ _ _ _).mp r.1)

theorem pattern (retry : Nat → Nat) (i : Nat) :
    bits false retry (200+i)=true ↔ i%40=0 ∨ i%40=10 ∨ i%40=20 ∨ i%40=34 := by
  rw [bits,physical,←high_iff payload,High,Code.plus,latched]
  rfl

theorem detected (retry : Nat → Nat) (keep : Nat → Bool) (h : Fair keep)
    (n : Nat) (b : Bool) :
    (∃i,n≤i ∧ Alarm (report (bits b retry) keep) i) ↔ b=false := by
  cases b
  · refine ⟨fun _ => rfl,fun _ => ?_⟩
    obtain ⟨t,l,f⟩ := h (200+n)
    obtain ⟨k,d,u,g⟩ := full_window payload (t-200)
    refine ⟨200+k,by omega,(report_alarm _ _ _).mpr ⟨?_,?_⟩⟩
    · rw [bits,physical_alarm]
      unfold Triple High
      simp only [Nat.add_assoc,Code.plus,latched]
      simpa only [Triple,High,Code.plus] using g
    exact ⟨f _ (by omega) (by omega),f _ (by omega) (by omega),f _ (by omega) (by omega)⟩
  exact ⟨fun ⟨i,_,r⟩ => (silent retry keep i r).elim,fun g => by contradiction⟩

end Rule30.DoubleRelay.Bobbin.Track.Latch.Pair
