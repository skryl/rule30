import Rule30.CompassQueueFlareSpoolClock

/-! The fixed pins 21 and 10 read the generated final pair and singleton for every width. The ordinary cyclic tag computation is verified at every contact, without an extra write rule. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Spool

open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice)
open Mill.Socket (bare clock Quiet Hit)
set_option Elab.async false

open Mill (slide slideRun slideWord)
open Drift.Scan (yes date)
open Drift.Scan.Switch (mark line testAt arrive watch ring flip field)
open Center (word_bit)
open Center.Reverse (word short)

variable {n p j s : Nat} {b : Bool} {f : Nat → Row}

theorem Sync.low (h : Sync f (limit n) b s) (l : openAt n b p) (w : s<p+1) :
    observe f n (2*p) (start (p+1))=source n b (2*p) := by
  have g : relevant (limit n) b (p+1) := l.imp_left (by omega)
  obtain ⟨a,d,_⟩ := h.levels g
  have r := h.front _ w g
  rw [early,brief] at r
  simp only [observe,d,Bool.false_eq_true,if_false,a,if_true,show 2*p/2=p by omega,r,pair_at l]

theorem Sync.high (h : Sync f (limit n) b s) (l : openAt n b p) (w : s≤p+1) :
    observe f n (2*p+1) (testAt (p+1))=source n b (2*p+1) := by
  have g : relevant (limit n) b (p+1) := l.imp_left (by omega)
  have v := (h.read _ (by omega) w g).1
  rw [late,brief] at v
  simp only [observe,(h.levels g).2.2,if_true,show (2*p+1)/2=p by omega,
    show testAt (p+1)-24=start (p+1) by unfold testAt start;omega,v,single_at l]

theorem Sync.empty (h : Sync f (limit n) true s) :
    observe f n (2*limit n) (date (limit n))=source n true (2*limit n) := by
  obtain ⟨_,u,v⟩ := (h.stop rfl).first.1
  simp only [observe,v,u,Bool.false_eq_true,if_false,done]

theorem Sync.correct (h : Sync f (limit n) b 0) (l : allowed n b j) :
    sample f n j=source n b j := by
  by_cases a : openAt n b (j/2)
  · by_cases e : j%2=0
    · rw [show j=2*(j/2) by omega,sample,h.at_pair a,h.low a (by omega)]
    rw [show j=2*(j/2)+1 by omega,sample,h.at_single a,h.high a (by omega)]
  have r : b=true := by cases b;exact False.elim (a (.inr rfl));rfl
  have u : ¬j/2<limit n := fun g => a (.inl g)
  have e : j=2*limit n := by
    have o := l.resolve_right (by simp [r]);omega
  subst b
  rw [e,sample,h.at_empty,h.empty]

theorem Sync.stopped (h : Sync f (limit n) true 0) :
    First (fun j => CTS.halted (sample f n j)) (2*limit n) ∧
    First (double (line0 f)) (contact f (2*limit n)) := by
  rw [h.at_empty]
  refine ⟨⟨?_,?_⟩,(h.stop rfl).first⟩
  · dsimp only
    rw [h.correct (.inl (Nat.le_refl _)),done];rfl
  intro i l
  dsimp only
  rw [h.correct (.inl (by omega : i≤2*limit n))]
  exact active (.inl l)

theorem Sync.running (h : Sync f (limit n) false 0) (j : Nat) :
    ¬CTS.halted (sample f n j) ∧ ¬double (line0 f) j := by
  rw [h.correct (.inr rfl : allowed n false j)]
  exact ⟨active (.inr rfl),(h.go rfl).absent _⟩

theorem matched (n : Nat) (b : Bool) (l : allowed n b j) :
    sample (path n b) n j=source n b j :=
  (sync n b).correct l

theorem written (n : Nat) (b : Bool) :
    let x := path n b
    let k := limit n
    sample x n (2*n+2)=low (pad n ++ [false,!b]) ∧
    sample x n (2*k-2)=low [false,!b] ∧
    sample x n (2*k-1)=high [!b] ∧
    contact x (2*k-2)=start k ∧ contact x (2*k-1)=testAt k ∧
    x (start k) 21=b ∧ x (testAt k) 10=(!b) := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [matched _ _ (.inl (by unfold limit;omega))]
    exact (posted n b).1
  · rw [matched _ _ (.inl (by omega))]
    exact (posted n b).2.1
  · rw [matched _ _ (.inl (by omega))]
    exact (posted n b).2.2
  · rw [show 2*limit n-2=2*(limit n-1) by unfold limit;omega,
      (sync n b).at_pair (Or.inl (by unfold limit;omega)),Nat.sub_add_cancel (by unfold limit;omega)]
  · rw [show 2*limit n-1=2*(limit n-1)+1 by unfold limit;omega,
      (sync n b).at_single (Or.inl (by unfold limit;omega)),Nat.sub_add_cancel (by unfold limit;omega)]
  cases b
  · rw [path,if_neg (by decide),Mill.Socket.orbit,Mill.Socket.orbit,
      same (j:=59) (by unfold start;omega),
      same (i:=38+10+39*↑(testAt (limit n))) (j:=126) (by unfold testAt;omega)]
    decide
  have a := (approach (by unfold limit;omega : 0<limit n) (Nat.le_refl _)).read.1
  rw [←run_add,show entry (limit n)+4=start (limit n) by unfold entry start;omega,
    Nat.sub_self,show point 0=21 by decide] at a
  have u := (Drift.Scan.Switch.comparison (Nat.le_refl (limit n))).1
  rw [Nat.sub_self,show line 0=10 by decide] at u
  exact ⟨a,u⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Spool
