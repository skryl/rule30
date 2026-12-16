import Rule30.WatchHeadCanalTwinNorFIFOAlarm

/-! The two consecutive send blocks regenerate a and b in turn.
The resulting pair at the second boundary is in order (b,a).
An edit there replaces exactly these two pending source letters. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinNor.FIFO
open Meter.Thirteen
open Flare.Focus.Path (state)
open Write (eval letter)
set_option Elab.async false

def boundary (n : Nat) := 3*n+2
def position (n m : Nat) := Write.site (start n m) (boundary n)
def modified (n m : Nat) (a b c d : Bool) (e : Row) :=
  Write.replay (install n m a b e) (start n m) (boundary n) (d,c)

theorem emitted (n m : Nat) (a b : Bool) (e : Row) :
    let x := install n m a b e
    let a₀ := Write.atBlock x (start n m) (3*n)
    let b₀ := Write.atBlock x (start n m) (3*n+1)
    Write.heads a₀=letter a ∧ Write.appendAt a₀=[a] ∧
    Write.heads b₀=letter b ∧ Write.appendAt b₀=[b] ∧
    Shown (run x (Write.duration (3*n+1))) (Write.site (start n m) (3*n+1)) (a,!b) ∧
    Shown (run x (Write.duration (boundary n))) (position n m) (b,a) := by
  let s := Write.command Write.send
  let p := zeros (3*n)
  let q := finish n
  have l : (code n).length=count n := (sizes n).2.2
  have g := Write.mounted (code n) (initial a b) e m
  rw [l] at g
  have r : code n=p++s::s::q := by simp [code,sends,p,s,q]
  have t : code n=(p++[s])++s::q := by rw [r,List.append_assoc];rfl
  change Write.Loaded (install n m a b e) (start n m) (code n) (initial a b) at g
  have h := g
  have w := g
  rw [r] at h
  rw [t] at w
  have h₁ := h.report
  have w₁ := w.report
  have w₂ := w.follow.visible
  have g₂ := (Write.Loaded.follow (p:=sends n) (q:=finish n) g).visible
  have u : p.length=3*n := List.length_replicate
  have v : eval (p++[s]) (initial a b)=(a,!b) := by
    rw [eval,List.foldl_append]
    change eval [s] (eval (zeros (3*n)) (initial a b))=_
    rw [zeroEval];cases a <;> rfl
  rw [u,zeroEval] at h₁
  rw [List.length_append,u,v] at w₁ w₂
  rw [(sizes n).1,evalSends] at g₂
  refine ⟨?_,?_,?_,?_,w₂,g₂⟩
  · cases a <;> exact h₁.1
  · cases a <;> exact h₁.2
  · cases b <;> exact w₁.1
  cases b <;> exact w₁.2

theorem pendingState (n : Nat) (a b : Bool) :
    current n a b (3*boundary n)=CTS.initial Cycle.program (pending n a b) := by
  have h := (sent n a b).endState
  rw [(sizes n).1] at h
  exact h

theorem edit (n m : Nat) (a b c d : Bool) (e : Row) :
    let y := modified n m a b c d e
    let r := y (Write.duration (boundary n))
    Shown r (position n m) (d,c) ∧
    Trace r (position n m) (pending n c d) (n+1) ∧
    Alarms y n m c d := by
  obtain ⟨h,j⟩ := Write.restart (sends n) (finish n) (initial a b) (d,c) e m
  have l : (sends n++finish n).length=count n := (sizes n).2.2
  rw [l,(sizes n).1] at h j
  rw [evalFinish] at j
  have u := (flushed n c d).trace h
  rw [(sizes n).2.1] at u
  exact ⟨h.visible,u,alarms j⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinNor.FIFO
