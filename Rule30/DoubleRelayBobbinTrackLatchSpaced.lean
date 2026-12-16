import Rule30.DoubleRelayBobbinTrackLatchFour
import Rule30.DoubleRelayBobbinTrackLatchGaps

/-! Arbitrarily many suppressed reports with spacing at least 27.
This includes losing the same high in every 40-command recurrence.
It works for positive bit reports and also for accepted intervals
between external launch dates or between moving Queue strobes. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Four
open HiddenTile.Ivy.Fifo (Word)
open TrackClock (gap accepts)
set_option Elab.async false

def Spaced (keep : Nat → Bool) :=
  ∀i j,i<j → j<i+27 → keep i=true ∨ keep j=true

def Heard (r : Nat → Prop) (keep : Nat → Bool) (i : Nat) := r i ∧ keep i=true

def Tuned (r : Nat → Prop) (t : Nat) :=
  ∀i,r (t+i) ↔ i%40=0 ∨ i%40=10 ∨ i%40=20 ∨ i%40=34

variable {r : Nat → Prop} {keep : Nat → Bool} {t : Nat}

private theorem advance (u : Tuned r t) (n : Nat) : Tuned r (t+40*n) := by
  intro i
  rw [Nat.add_assoc,u,Nat.add_mod,Nat.mul_mod_right,Nat.zero_add,Nat.mod_mod]

private theorem next (u : Tuned r t) : Tuned r (t+40) := advance u 1

private theorem after (u : Tuned r t) (s : Spaced keep) (i k : Nat)
    (h : ¬keep (t+i)=true) (a : i<k) (b : k<i+27)
    (v : k%40=0 ∨ k%40=10 ∨ k%40=20 ∨ k%40=34) : Heard r keep (t+k) :=
  ⟨(u k).mpr v,(s (t+i) (t+k) (by omega) (by omega)).resolve_left h⟩

private theorem at_zero (u : Tuned r t) (s : Spaced keep) (h : ¬keep t=true) :
    ∃i,t≤i ∧ i≤t+40 ∧ Hit (Heard r keep) i := by
  by_cases a : keep (t+34)=true
  · exact ⟨t+10,by omega,by omega,10,14,Or.inl ⟨rfl,Or.inr rfl⟩,
      after u s 0 10 h (by decide) (by decide) (by decide),
      after u s 0 20 h (by decide) (by decide) (by decide), (u 34).mpr (by decide),a⟩
  exact ⟨t+40,by omega,by omega,10,10,Or.inl ⟨rfl,Or.inl rfl⟩,
    after u s 34 40 a (by decide) (by decide) (by decide),
    after u s 34 50 a (by decide) (by decide) (by decide),
    after u s 34 60 a (by decide) (by decide) (by decide)⟩

private theorem at_ten (u : Tuned r t) (s : Spaced keep) (h : ¬keep (t+10)=true) :
    ∃i,t≤i ∧ i≤t+80 ∧ Hit (Heard r keep) i := by
  by_cases a : keep (t+40)=true
  · exact ⟨t+20,by omega,by omega,14,6,Or.inr (Or.inl ⟨rfl,rfl⟩),
      after u s 10 20 h (by decide) (by decide) (by decide),
      after u s 10 34 h (by decide) (by decide) (by decide),(u 40).mpr (by decide),a⟩
  obtain ⟨i,l,k,g⟩ := at_zero (next u) s a
  exact ⟨i,by omega,k,g⟩

theorem within (u : Tuned r t) (s : Spaced keep) :
    ∃i,t≤i ∧ i≤t+120 ∧ Hit (Heard r keep) i := by
  by_cases h : keep t=true
  · by_cases g : keep (t+10)=true
    · by_cases f : keep (t+20)=true
      · exact ⟨t,by omega,by omega,10,10,Or.inl ⟨rfl,Or.inl rfl⟩,
          ⟨(u 0).mpr (by decide),h⟩,⟨(u 10).mpr (by decide),g⟩,(u 20).mpr (by decide),f⟩
      by_cases a : keep (t+50)=true
      · exact ⟨t+34,by omega,by omega,6,10,Or.inr (Or.inr ⟨rfl,rfl⟩),
          after u s 20 34 f (by decide) (by decide) (by decide),
          after u s 20 40 f (by decide) (by decide) (by decide),(u 50).mpr (by decide),a⟩
      obtain ⟨i,l,k,p⟩ := at_ten (next u) s a
      exact ⟨i,by omega,k,p⟩
    obtain ⟨i,l,k,p⟩ := at_ten u s g
    exact ⟨i,l,by omega,p⟩
  obtain ⟨i,l,k,p⟩ := at_zero u s h
  exact ⟨i,l,by omega,p⟩

theorem recurring (u : Tuned r t) (s : Spaced keep) (n : Nat) :
    ∃i,n≤i ∧ Hit (Heard r keep) i := by
  obtain ⟨i,l,_,g⟩ := within (advance u n) s
  exact ⟨i,by omega,g⟩

variable {P v : Word} {H : Prop}

theorem sound (h : Emitter P v H) (a : ∀i,r i → High (initial P v) i)
    {j : Nat} (b : Hit (Heard r keep) j) : H := by
  have e : v≠[] := fun x => h.ongoing 0 ((Weave.empty v).mpr x)
  have g := unit e (mono b (fun i f => a i f.1))
  exact h.explicit.mp ((occurs P (false,v) e).mpr g)

theorem physical_iff (h : Emitter P v H) (retry : Nat → Nat) (s : Spaced keep) (n : Nat) :
    (∃j,n≤j ∧ Hit (Heard (fun i => read P v retry i=true) keep) j) ↔ H := by
  constructor
  · rintro ⟨_,_,e⟩
    exact sound h (fun i => (physical P v retry i).mp) e
  intro x
  obtain ⟨t,u⟩ := h.arrival.mpr x
  exact recurring (t:=t) (fun i => (u retry i).1) s n

def pulses (f : Nat → Nat) (i : Nat) := accepts (gap f i)

theorem timing_iff (h : Emitter P v H) (launch : Bool) (s : Spaced keep) (n : Nat) :
    (∃j,n≤j ∧ Hit (Heard (pulses (Clock.trace P v launch)) keep) j) ↔ H := by
  constructor
  · rintro ⟨_,_,e⟩
    exact sound h (fun _ => Clock.high h) e
  intro x
  obtain ⟨t,u⟩ := Clock.locked_high h x
  exact recurring (r:=pulses (Clock.trace P v launch)) (t:=t) (u launch) s n

end Rule30.DoubleRelay.Bobbin.Track.Latch.Four
