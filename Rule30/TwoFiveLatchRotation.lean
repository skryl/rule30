import Rule30.TwoFiveLatchOnce
import Rule30.TwoFeedbackFiveDwell

/-!
Five background turns give a 65-tick silent delay with unchanged
packet. All five turns recycle the same left profile.
-/
namespace Rule30.Two.Feedback.Five.Latch.Once
open Recurrent Control Routing.Op

private def plan (s : State) : Dense.Steps :=
  [(8,["33313","13333","13333","13333","31333"][s.val]!)]

private theorem checked (s : State) :
    Five.check (s+1) [140453] (plan s) 8 (packet s)=true := by decide +revert +kernel

def rotate : Device where
  tape := [140453]
  action s := s+1
  safe := by decide +kernel
  run := fun {_ _ s} h => Five.run_all (qs:=[140453]) (ps:=plan s) (s:=s+1)
    (by decide +kernel) h.base h.data (checked s)

def rest : Nat → Device
  | 0 => Device.skip
  | n+1 => rotate.seq (rest n)

theorem rest_codes (k : Nat) : (rest k).tape=List.replicate k 140453 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [rest,List.replicate_succ]
    change 140453::(rest k).tape=_
    rw [ih]

theorem quiet {n : Nat} {x y : Row} {s : State} (h : (rest n).Live x y s) :
    ¬hits x (13*(rest n).cost) := by
  induction n generalizing x y s with
  | zero => exact fun ⟨i,l,_⟩ => Nat.not_lt_zero i l
  | succ n ih =>
    rw [rest] at h ⊢
    rw [Device.cost_seq,split]
    rintro (⟨i,l,v⟩|v)
    · have u : LeftEq x ((Dense.cmd 140453).load (Dense.load (rest n).tape y)) := h.base
      have p := (readied (Dense.shielded (by decide +kernel)) u).1
      exact Marker.Kind.first.idle p h.data l v
    exact ih h.split.2 v

def delay := rest 5

theorem back (s : State) : delay.action s=s := by decide +revert +kernel

theorem wait : Tracks delay := by
  refine ⟨fun {s} h => (back s).symm ▸ h,back 0,?_,?_⟩
  · intro x y s _ h
    rw [back]
    exact iff_of_false (quiet h) (fun ⟨u,v⟩ => u v)
  intro x y s i j _ h l _ g _
  exact False.elim (quiet h ⟨i,l,g⟩)

theorem recycle : LeftEq (Dense.load delay.tape Dwell.profile) Dwell.profile := by
  rw [delay,rest_codes]
  exact Dwell.rotations 5

end Rule30.Two.Feedback.Five.Latch.Once
