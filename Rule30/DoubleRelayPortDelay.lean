import Rule30.DoubleRelayPortCycle

/-!
An intervention in an already written packet can either cause exhaustion
or delay the next occurrence of 11 by three passes. The times below
describe all hits of the fixed detectors on the continued orbits.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay

def splice (x : Row) (u t : Nat) := if t<u then run x t else run (flip (run x u)) (t-u)
def stopTime (k : Nat) := 39396*k+20361
def delayTime (k : Nat) := 39396*k+33493
def wait (b : Bool) := if b then 26719 else 7021

variable {a : Phase} {i t : Nat} {x : Row} {b : Bool}

theorem offset (a : Phase) (i d n : Nat) (h : (a.val+i)%3=d%3) :
    future a i (loop d) n=loop (d+n) := by
  have z : future a i (loop d) n=future 0 (a.val+i) (loop d) n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [future,future,ih]
      simp only [control,Nat.add_assoc,Fin.val_zero,Nat.zero_add]
  exact z.trans (shifted (a.val+i) d h n)

theorem Slot.rawDelay (h : Slot a i x (pending b)) (p : (a.val+i)%3=0) (t : Nat) :
    doubleWord.fires (run x t) ↔ ∃ n, t=39396*n+wait b := by
  have g (j : Nat) : future a i (pending b) j=4 ↔ j%6=if b then 4 else 1 := by
    cases b
    · rw [show pending false=loop 0 from rfl,offset _ _ _ _ (by omega),full]
      simp
    rw [show pending true=loop 3 from rfl,offset _ _ _ _ (by omega),full]
    simp;omega
  rw [doubleWord,h.events]
  constructor
  · rintro ⟨j,e,u⟩
    rw [g] at u
    exact ⟨j/6,by cases b <;> simp only [wait,if_true,Bool.false_eq_true,if_false] at * <;> omega⟩
  rintro ⟨n,e⟩
  cases b
  · exact ⟨6*n+1,by simp [wait] at e;omega,(g _).mpr (by simp)⟩
  exact ⟨6*n+4,by simp [wait] at e;omega,(g _).mpr (by simp)⟩

theorem Slot.continues (h : Slot a i x (pending b)) (p : (a.val+i)%3=0) (t : Nat) :
    ¬emptyAlarm.fires (run x t) := by
  rw [emptyAlarm,h.events]
  rintro ⟨j,_,v⟩
  cases b
  · rw [show pending false=loop 0 from rfl,offset _ _ _ _ (by omega)] at v
    exact nonzero _ v
  rw [show pending true=loop 3 from rfl,offset _ _ _ _ (by omega)] at v
  exact nonzero _ v

theorem Slot.exhausts (h : Slot a i x (pending true)) (p : (a.val+i)%3=1) (t : Nat) :
    emptyAlarm.fires (run x t) ↔ ∃ n, t=6566*n+13587 := by
  have e : control a i=1 := Fin.ext p
  have v : control a (i+1)=2 := Fin.ext (by change (a.val+(i+1))%3=2;omega)
  have u := h.next
  rw [e,show action 1 (pending true)=1 from rfl] at u
  have g := u.next
  rw [v,show action 2 1=0 from rfl,←run_add] at g
  by_cases r : t<6566
  · exact iff_of_false (h.quiet (by decide) r) (by rintro ⟨n,e⟩;omega)
  by_cases s : t<6566+6566
  · rw [show t=6566+(t-6566) by omega,run_add]
    exact iff_of_false (u.quiet (by decide) (by omega)) (by rintro ⟨n,e⟩;omega)
  rw [show t=6566+6566+(t-(6566+6566)) by omega,run_add,g.empty]
  exact ⟨fun ⟨n,e⟩ => ⟨n,by omega⟩,fun ⟨n,e⟩ => ⟨n,by omega⟩⟩

theorem delayLaw (k t : Nat) :
    doubleWord.fires (splice seed (delayTime k) t) ↔
      (∃ i≤k, t=39396*i+1118) ∨ ∃ n, t=39396*k+60212+39396*n := by
  have h : Slot 0 (6*k+6) (flip (run seed (delayTime k))) (pending true) :=
    (pendingOne k).2.switched
  rw [splice]
  split
  · rename_i a
    rw [flashes]
    unfold delayTime at a
    exact ⟨fun ⟨i,e⟩ => .inl ⟨i,by omega,e⟩,by
      rintro (⟨i,_,e⟩|⟨n,e⟩)
      · exact ⟨i,e⟩
      omega⟩
  rename_i a
  rw [h.rawDelay (by simp;omega)]
  unfold delayTime at *
  simp only [wait,if_true]
  exact ⟨fun ⟨n,e⟩ => .inr ⟨n,by omega⟩,by
    rintro (⟨i,_,e⟩|⟨n,e⟩)
    · omega
    exact ⟨n,by omega⟩⟩

theorem noStop (k t : Nat) : ¬emptyAlarm.fires (splice seed (delayTime k) t) := by
  have h : Slot 0 (6*k+6) (flip (run seed (delayTime k))) (pending true) :=
    (pendingOne k).2.switched
  rw [splice]
  split
  · exact quiet _
  exact h.continues (by simp;omega) _

theorem stopLaw (k t : Nat) :
    emptyAlarm.fires (splice seed (stopTime k) t) ↔ ∃ n, t=39396*k+33948+6566*n := by
  have h : Slot 0 (6*k+4) (flip (run seed (stopTime k))) (pending true) :=
    (pendingOne k).1.switched
  rw [splice]
  split
  · rename_i a
    unfold stopTime at a
    exact iff_of_false (quiet _) (by rintro ⟨n,e⟩;omega)
  rw [h.exhausts (by simp;omega)]
  unfold stopTime at *
  exact ⟨fun ⟨n,e⟩ => ⟨n,by omega⟩,fun ⟨n,e⟩ => ⟨n,by omega⟩⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay
