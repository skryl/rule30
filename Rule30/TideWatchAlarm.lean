import Rule30.TideWatchContacts
import Rule30.TideWatchOutcomes

/-! Ordinary halting on both one-bit inputs, plus three genuinely
generated commands that can each independently change the verdict.
No trigger date or phase is used by the detector. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Tidepool.Watch
open Fast (Top Clock)
open Binary (age parse Move State)
open Focus.Path (live state)
open Ruler (frame)
open Pulse (Word)

open Rule30.Penta.Match.Tide renaming Lane → TapeLane, Drives → Driven
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
variable {x y : Row} {n t u k d : Nat} {b : Bool}

theorem source (b : Bool) :
    Halts CTS.next CTS.halted (CTS.initial Repeat.loop [b]) ↔ b=false := by
  cases b
  · exact iff_of_true ⟨1,Repeat.control.1⟩ rfl
  apply iff_of_false _ (by decide)
  rintro ⟨i,h⟩
  change (Repeat.tape true i).tape=[] at h
  rw [Repeat.marked] at h
  contradiction

theorem exact (b : Bool) :
    heard (fun t => run (row b) t 6) ↔
      Halts CTS.next CTS.halted (CTS.initial Repeat.loop [b]) := by
  rw [←plain,all,source]
  cases b <;> decide

theorem alarm : First (fun t => run (row false) t 6) 68 := by
  rw [←plain]
  exact first _ _ _ _ (by decide)

theorem forever : ∀t,run (row true) t 6=Rule30.TideKernel.Watch.tone t := by
  have h := live
  rw [plain] at h
  exact h

def isolated (k : Nat) := plan (decide (k=1)) (decide (k=2)) (decide (k=3))
def response (k : Nat) := if k=1 then 134 else if k=2 then 310 else 420

theorem single (i : Fin 4) (l : i.val≠0) (n : Nat) :
    isolated i.val n=if n=visit i.val then some (ray i.val+visit i.val) else none := by
  rcases i with ⟨_|_|_|_|i,w⟩
  · contradiction
  · simp [isolated,plan,visit,ray]
  · simp [isolated,plan,visit,ray]
  · simp [isolated,plan,visit,ray]
  omega

theorem after {p : Plan} (g : ∀n,n<t → p n=none) (h : p t=some k) (l : 0<t) (x : Row) :
    path x p t=flip (run x t) (some k) := by
  cases t with
  | zero => contradiction
  | succ t => rw [path,h,earlier _ _ (fun n e => g n (by omega)),run]

theorem actual (i : Fin 4) (l : i.val≠0) :
    (fun j => path (row true) (isolated i.val) (visit i.val) (j+↑(visit i.val)))=
      changed i.val := by
  have g (n : Nat) (e : n<visit i.val) : isolated i.val n=none := by
    rw [single i l,if_neg (by omega)]
  have h := single i l (visit i.val)
  rw [if_pos rfl] at h
  have v : 0<visit i.val := (show ∀j : Fin 4,j.val≠0 → 0<visit j.val by decide) i l
  funext j
  rw [after g h v,flip,changed,position]
  simp only [show j+↑(visit i.val)=6+↑(ray i.val+visit i.val:Nat) ↔ j=6+↑(ray i.val) by omega]

theorem causal (i : Fin 4) (l : i.val≠0) :
    run (row true) (visit i.val) (siteAt i.val)=true ∧
    path (row true) (isolated i.val) (visit i.val) (siteAt i.val)=false ∧
    (∀k w,¬Binary.parse (clock true) 1
      (fun j => path (row true) (isolated i.val) (visit i.val) (j+↑(visit i.val)))
      k (true::w)=true) ∧
    First (sensor (row true) (isolated i.val)) (response i.val) := by
  have r := (generated i l).2.2
  refine ⟨r,?_,?_,?_⟩
  · have e := congrFun (actual i l) (6+↑(ray i.val))
    rw [siteAt,e,changed,if_pos rfl,position]
    unfold siteAt at r
    rw [r];rfl
  · rw [actual i l]
    exact noHigh i
  have p : due true (decide (i.val=1)) (decide (i.val=2)) (decide (i.val=3))=response i.val :=
    (show ∀j : Fin 4,j.val≠0 →
      due true (decide (j.val=1)) (decide (j.val=2)) (decide (j.val=3))=response j.val by decide) i l
  rw [←p]
  exact first _ _ _ _ (by rw [p];unfold response;split <;> first | decide | split <;> decide)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Tidepool.Watch
