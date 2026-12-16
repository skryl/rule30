import Rule30.CompassQueueFlareSpoolToggle

/-! The western region is restored after a veto. At the last station, the same guard pin also masks the shield's arbitrary eastern continuation. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Spool.Toggle

open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice)
open Mill.Socket (bare clock Quiet Hit)
set_option Elab.async false

open Mill (slide slideRun slideWord)
open Drift.Scan (yes date)
open Drift.Scan.Switch (mark line testAt arrive watch ring flip field)
open Center (word_bit)
open Center.Reverse (word short)

open Drift.Scan.Switch (pulse caught joins stopped silent fired)

variable {k r s d q : Nat} {x : Row} {b : Bool}

theorem fixed (u:s≤k) (g:s<r) :
    Cut.Locked (field (test k true s (start r)) (k-s)) 8 ∧
    Cut.Locked (field (test k true s (testAt r)) (k-s)) 10 := by
  constructor
  · have h := stopped (Drift.Scan.Switch.packet u) (t:=start r-testAt s)
      (by unfold start testAt;omega)
    rw [show (6+(start r-testAt s-7))%11=8 by unfold start testAt;omega] at h
    rw [test,watch,if_neg (by unfold start testAt;omega)]
    exact h
  have h := stopped (Drift.Scan.Switch.packet u) (t:=testAt r-testAt s)
    (by unfold testAt;omega)
  rw [show (6+(testAt r-testAt s-7))%11=10 by unfold testAt;omega] at h
  rw [test,watch,if_neg (by unfold testAt;omega)]
  exact h

theorem block (h : Cut.Locked (field x 0) 8) : x 9=true := by
  have tab : ∀ i : Fin 512,
      (Flare.shield 8).testBit i.val=true → i.val.testBit 3=true := by decide +kernel
  have p := tab ⟨word (field x 0) 6 9,short ..⟩ h.2
  dsimp only at p
  rw [word_bit _ _ (show 3<9 by decide),field,slide] at p
  exact p

theorem away (a : s<r) (u : s≤k) : Reads (test k true s) r (k-r) false := by
  obtain ⟨g,h⟩ := fixed u a
  by_cases e : k=s
  · rw [show k-s=0 by omega] at g
    simp [Reads,early,late,brief,block g]
  have v := g.1 (point (k-r)-286*↑(k-s:Nat)) (by unfold point;omega)
  rw [field,slide,Int.sub_add_cancel,same (j:=59) (by unfold point;omega)] at v
  have v' : bit 59=false := by decide
  have y (q : Nat) (l : q<k-s) : test k true s (testAt r) (line q)=true := by
    have p := h.1 (line q-286*↑(k-s:Nat)) (by unfold line;omega)
    rw [field,slide,Int.sub_add_cancel,same (j:=126) (by unfold line;omega)] at p
    rw [p];decide
  simp [Reads,early,late,v,v',y 0 (by omega),y (k-r) (by omega)]

theorem aligned (u : s≤k) (b : Bool) : Sync (test k b s) k (!b) s := by
  refine ⟨?_,?_,?_,?_⟩
  · intro p
    have e : b=false := by simpa using p
    subst b
    have h := fired s (k-s)
    rw [Nat.add_sub_of_le u] at h
    exact h
  · intro p
    have e : b=true := by simpa using p
    subst b
    exact Drift.Scan.Switch.silent u
  · intro r l g p
    by_cases e : r=s
    · subst r;exact current l u b
    cases b
    · have w := p.resolve_right (by decide)
      have v := (towards (by omega : s<r) w).2
      rw [show decide (k-r=0)=decide (k=r) by simp only [decide_eq_decide];omega] at v
      exact v
    exact (away (by omega : s<r) u).2
  intro r g p
  cases b
  · exact (towards g (p.resolve_right (by decide))).1
  exact (away g u).1

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Spool.Toggle
