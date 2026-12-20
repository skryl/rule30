import Rule30.LampStopBorrowToggleResume
import Rule30.LampStopBorrowToggleBoundary

/-! A live entry after an arbitrary record of a finite program. The
initial eastern half-line is free. All-time alarm exclusion includes
the handoff into the final checkerboard. -/
namespace Rule30.LampStop.Borrow.Toggle.Resume.Finite
open HiddenTile (Strip)
open Closed (strip seed)
set_option Elab.async false
set_option maxHeartbeats 1500000

def At (x : Row) (f : Program) (s : Bool) (m n : Nat) :=
  n≤4*m ∧ Fits x (face (record f s n) (strip (tape f) n (4*m-n)))

variable {x : Row} {f : Program} {s : Bool} {m n : Nat}

theorem enter (h : Fits x (face (pulse true s 1) (strip (tape f) 2 (4*m-2))))
    (a : f 0=true) (l : 0<m) : At x f s m 2 := by
  refine ⟨by omega,?_⟩
  rw [show record f s 2=pulse (f 0) s 1 from Watch.next_record f s 0 1,a]
  exact h

theorem next (h : At x f s m n) (k : Nat) (l : n+k≤4*m) :
    At (run x (24*k)) f s m (n+k) := by
  induction k with
  | zero => simpa [Rule30.run] using h
  | succ k ih =>
    obtain ⟨_,u⟩ := ih (by omega)
    rw [show 4*m-(n+k)=4*m-(n+k+1)+1 by omega] at u
    rw [Nat.mul_succ,run_add]
    exact ⟨l,Closed.one u⟩

theorem compare (h : At x f s m n) (k : Nat) (l : n+k≤4*m) :
    Fits (run x (24*k)) (run (seed f s m) (24*n+24*k)) := by
  have u : Fits (seed f s m) (seed f s m) := fun _ _ => rfl
  rw [←Nat.mul_add]
  intro i e
  rw [(next h k l).2 i e,Closed.reached u _ l i e]

theorem register (h : At x f s m n) (t k : Nat) (l : 24*n+t=96*k) (a : k≤m) :
    run x t (-19)=value f s k := by
  have u : Fits (seed f s m) (seed f s m) := fun _ _ => rfl
  have q := compare h (t/24) (by omega) (-19) (by decide)
  rw [show 24*(t/24)=t by omega,l,Closed.register u k a] at q
  exact q

theorem read (h : At x f s m n) (k : Nat) (l : n+k≤4*m) :
    Strip (run x (24*k)) (-23) 24 (record f s (n+k)).bits := by
  intro i e
  rw [(next h k l).2 _ (by omega)]
  exact face_sites _ _ _ e

theorem seven (h : At x f s m n) (t j : Nat) (l : j<7) (b : 24*n+t<96*m) :
    run x t (-19+↑j)=run (board f s) (24*n+t) (-19+↑j) := by
  have u : Fits (board f s) (board f s) := fun _ _ => rfl
  let k := t/24
  let r := t%24
  have w : t=24*k+r := by unfold k r;omega
  have z : r<24 := by unfold r;omega
  have a : Strip (run (run x (24*k)) 24) (-23) 24 (record f s (n+k+1)).bits := by
    rw [←run_add,←Nat.mul_succ,show n+k+1=n+(k+1) by omega]
    exact read h _ (by omega)
  have d : Strip (run (run (board f s) (24*(n+k))) 24) (-23) 24
      (record f s (n+k+1)).bits := by
    rw [←run_add,←Nat.mul_succ]
    exact Toggle.read u _
  rw [w,show 24*n+(24*k+r)=24*(n+k)+r by omega,run_add,run_add (board f s),
    Watch.read (legal f s _) (read h k (by omega)) a z l,
    Watch.read (legal f s _) (Toggle.read u _) d z l]

theorem tail (h : At x f s m n) (t : Nat) (l : 96*m≤24*n+t) :
    ¬Watch.detector.fires (run x t) ∧ ¬Probe.detector.fires (run x t) := by
  have b := h.1
  let j := 4*m-n
  have r : n+j=4*m := by unfold j;omega
  have a := (next h j (by omega)).2
  rw [r,Nat.sub_self,strip] at a
  have p : HiddenTile.Restart.Past (run x (24*j)) (-23) := by
    intro i e
    rw [a i (by omega),face,if_pos e,Closed.rest]
  obtain ⟨u,v,d,_⟩ := Watch.previous f s m
  have q : Strip (run x (24*j)) (-23) 24 (pulse u v 3).bits := by
    intro i e
    rw [a _ (by omega),d]
    exact face_sites _ _ _ e
  rw [show t=24*j+(t-24*j) by omega,run_add]
  refine ⟨Closed.silent p q _,?_⟩
  intro hit
  have g := (Probe.fires _).mp hit 0
  have w := Closed.permanent p (t-24*j) (-36) (by decide)
  exact Bool.false_ne_true (g.symm.trans w)

theorem watch (h : At x f s m n) (t : Nat) :
    Watch.detector.fires (run x t) ↔ 24*n+t<96*m ∧
    (24*n+t)%96=24 ∧ value f s ((24*n+t)/96)=true ∧ f ((24*n+t)/96)=true := by
  by_cases l : 24*n+t<96*m
  · have u : Fits (board f s) (board f s) := fun _ _ => rfl
    rw [and_iff_right l,←Watch.exact_time u]
    apply forall_congr'
    intro i
    exact iff_of_eq (congrArg (fun z => z=Watch.detector.pattern.get i) (seven h t i.val i.isLt l))
  simp [l,(tail h t (by omega)).1]

theorem probe (h : At x f s m n) (t : Nat) :
    Probe.detector.fires (run x t) ↔
      ∃k,k+1<m ∧ 24*n+t=96*(k+1) ∧ value f s k=true ∧ f k=true ∧ f (k+1)=true := by
  have u : Fits (seed f s m) (seed f s m) := fun _ _ => rfl
  have b (k : Nat) (z : k<m) (l : 24*n+t=96*k) :
      Probe.detector.fires (run x t) ↔ Probe.detector.fires (run (seed f s m) (24*n+t)) := by
    have q := compare h (t/24) (by omega)
    rw [show 24*(t/24)=t by omega] at q
    rw [Probe.fires,Probe.fires]
    apply forall_congr'
    intro i
    rw [q _ (by omega)]
  constructor
  · intro e
    have l : 24*n+t<96*m := by
      by_cases d : 24*n+t<96*m
      · exact d
      exact False.elim ((tail h t (by omega)).2 e)
    have z : Probe.Center (run (board f s) (24*n+t)) := by
      intro i
      rw [←seven h t i.val i.isLt l]
      exact Probe.center e i
    have q := Probe.center_time (f:=f) (s:=s) (fun _ _ => rfl) _ z
    exact (Closed.probe u _).mp ((b _ (by omega) q).mp e)
  rintro ⟨k,r,l,m⟩
  exact (b _ r l).mpr ((Closed.probe u _).mpr ⟨k,r,l,m⟩)

end Rule30.LampStop.Borrow.Toggle.Resume.Finite
