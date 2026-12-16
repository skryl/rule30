import Rule30.TagRelayVetoEdit

/-! The two exchanged bits are read exactly once as original inputs.
Either diagnostic assignment can change the later generated mark.
Every subsequent high then issues the next 00100. Indefinitely late
cancellation suppresses all later highs. -/
namespace Rule30.TagRelay.Veto
open HiddenTile HiddenTile.Holly HiddenTile.Holly.Home
open Rotor.Front.Pair.Compass.Siren (after add)
open QueueVeto
open Head (edited)

variable {x : Row} {r s : Nat} {a b : Bool}

theorem Loaded.pins (g : Loaded x r s a b) :
    Stock.pin x (place r)=a ∧ Stock.pin x (spare r s)=b ∧
    Stock.pin x (trial r s)=alert a b := by
  have e := bounds r s
  rw [g.read,g.read,g.read,actual _ _ _ _ (by omega),actual _ _ _ _ (by omega),
    if_pos rfl,if_neg (by omega),if_pos rfl,(before _ _ _ _).done,(atTest _ _).1]
  exact ⟨rfl,rfl,rfl⟩

theorem Loaded.depends (g : Loaded x r s a b) (v : Bool) :
    edited x (place r) v (period*trial r s+66987) 1184=alert v b ∧
    edited x (spare r s) v (period*trial r s+66987) 1184=alert a v := by
  have e := bounds r s
  rw [(g.first v).future (by unfold trial;omega),(g.second v).future (by unfold trial;omega),
    (before _ _ _ _).done,(before _ _ _ _).done,(atTest _ _).1,(atTest _ _).1]
  exact ⟨rfl,rfl⟩

theorem Loaded.report (g : Loaded x r s (!b) b) (v : Bool) (t : Nat) :
    (detector.fires (edited x (trial r s) v t) ↔ ∃m,trial r s<m ∧ t=anchor m ∧ v=true) ∧
    (Permit.heard (edited x (trial r s) v) t ↔ ∃m,trial r s<m ∧ t=anchor m ∧ v=true) := by
  have u := (g.generated v).revised (Nat.le_refl _) t
  have e : hit r s (!v) v t ↔ ∃m,trial r s<m ∧ t=anchor m ∧ v=true := by
    apply exists_congr
    intro m
    simp [alert,and_left_comm]
  exact ⟨u.1.trans e,u.2.trans e⟩

def renew (r s n : Nat) := done r s+(5*n+2)

theorem lap (r s n : Nat) (b : Bool) :
    (after (beginAt r s (!b) b) (renew r s n)).tape=[true,false,false] ∧
    (after (beginAt r s (!b) b) (renew r s n+1)).tape=[false,false]++live := by
  rw [exchange,renew,add _ (done r s),sameQueue,add,(laps n).done,
    Nat.add_assoc,add _ (done r s),sameQueue,Nat.add_assoc,add _ (5*n),(laps n).done]
  exact ⟨rfl,rfl⟩

theorem Loaded.high (g : Loaded x r s (!b) b) (n : Nat) : Stock.pin x (renew r s n)=true := by
  rw [g.read,head,(lap r s n b).1]
  rfl

theorem Loaded.suppress (g : Loaded x r s (!b) b) (n : Nat) :
    Change x r s (!b) b (renew r s n) false false false := by
  have h := (g.turn (renew r s n)).round
  rw [program,renew,issued,tail,show (5*n+2)%5=2 by omega,reported] at h
  refine ⟨g,?_⟩
  rw [Stock.latch,run_add,renew,Nat.add_assoc,reported]
  have u : cell false false (5*n+2+1)=3 := by rw [cell];simp [alert]
  have a : cell (!b) b (5*n+2)=(if b then 4 else 5) := by cases b <;> rfl
  have q : post 4 (Head.replaceFirst (cell (!b) b (5*n+2)) false)=3 := by
    rw [a];cases b <;> rfl
  rw [u,←q]
  exact write (m:=4) h false

private theorem silentAfter (r s m : Nat) (h : done r s+2<m) :
    head (after (beginAt r s false false) m)=false := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (show done r s≤m by omega)
  rw [add,resumed,←(steady _ _ _).1,
    show cell false false u=3 by rw [cell];simp [alert];omega]
  unfold tail
  split <;> rfl

theorem Loaded.feedback (g : Loaded x r s (!b) b) (n t : Nat) :
    let k := renew r s n
    Stock.pin x k=true ∧ Stock.pin x (k+5)=true ∧
    (∀m,k<m → edited x k false (period*m+66987) 1184=false) ∧
    (detector.fires (edited x k false t) ↔ ∃m,trial r s<m ∧ m≤k ∧ t=anchor m ∧ b=true) ∧
    (Permit.heard (edited x k false) t ↔ detector.fires (edited x k false t)) := by
  have f := g.suppress n
  refine ⟨g.high _,?_,?_,?_,?_⟩
  · rw [show renew r s n+5=renew r s (n+1) by unfold renew;omega,g.high]
  · intro m l
    rw [f.future l]
    exact silentAfter _ _ _ (by unfold renew at l;omega)
  · rw [f.spatial]
    apply exists_congr
    intro m
    by_cases e : m≤renew r s n
    · simp [e,alert,and_left_comm]
    simp [e,alert]
  rw [f.temporal,f.spatial]

end Rule30.TagRelay.Veto
