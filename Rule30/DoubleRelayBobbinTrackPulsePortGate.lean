import Rule30.DoubleRelayBobbinTrackPulsePortMarker

/-! At the gate only the western cells and a single data bit are needed.
An ordinary update emits two copies of its complement and returns to
a ready B75 row. The same facts apply after a single-site replacement. -/
namespace Rule30.DoubleRelay.Bobbin.Track.PulsePort
open ForwardLoom.B75.Pulse
set_option Elab.async false

variable {x y : Row} {b : Bool}

def set (x : Row) (c : Bool) : Row := fun i => if i=4 then c else x i

theorem single (x : Row) (c : Bool) (i : Int) (l : i≠4) :
    set x c i=x i := if_neg l

theorem gate.same (h : gate x b) : set x b=x := by
  funext i
  by_cases d : i=4
  · subst i
    exact h.2.2.2.2.symm
  · exact single x b i d

theorem gate.west (h : gate x b) (w : ∀i,i<4 → y i=x i) :
    gate y (y 4) := by
  obtain ⟨a,d,e,f,_⟩ := h
  exact ⟨fun j => (w _ (by omega)).trans (a j),
    (w _ (by decide)).trans d,(w _ (by decide)).trans e,(w _ (by decide)).trans f,rfl⟩

theorem gate.replace (h : gate x b) (c : Bool) : gate (set x c) c :=
  h.west (y:=set x c) fun i l => single _ _ i (by omega)

theorem gate.through (h : gate x b) (k : Nat) (l : k≤5) :
    Stage (run x k) b (3+k) := by
  induction k with
  | zero => exact h.stage
  | succ k ih => exact (ih (by omega)).next (by omega)

theorem gate.quiet (h : gate x b) (k : Nat) (l : k<5) :
    ¬mark (run x k) := by
  rw [marked (h.through k (by omega)) (by omega)]
  intro v
  have := v.1
  omega

theorem gate.echo (h : gate x b) : run x 2 2=(!b) := by
  have j := h.1 0
  have w : x 0=true := j
  obtain ⟨_,a,d,e,f⟩ := h
  change localRule (localRule (x 0) (x 1) (x 2))
      (localRule (x 1) (x 2) (x 3)) (localRule (x 2) (x 3) (x 4))=(!b)
  rw [w,a,d,e,f]
  cases b <;> rfl

theorem gate.second (h : gate x b) : run x 4 2=(!b) :=
  (show Stage (run x 4) b 7 from h.through 4 (by decide)).endValue.2

theorem gate.reset (h : gate x b) : Ready (run x 5) := by
  have z := h.through 5 (by decide)
  exact ⟨z.1,ends b ⟨_,bound _⟩ z.2⟩

theorem gate.last (h : gate x b) :
    run x 5 1=(!b) ∧ run x 5 2=(!b) := by
  have z := h.through 5 (by decide)
  rw [←low (run x 5),←nextBit (run x 5)]
  exact (by decide +kernel : ∀f : Bool,∀i : Fin 32,
    (mask f 8).testBit i.val=true →
    i.val.testBit 0=(!f) ∧ i.val.testBit 1=(!f)) _ ⟨_,bound _⟩ z.2

theorem gate.disabled (h : gate x true) : ¬mark (run x 5) := by
  intro q
  have v := h.last.2
  rw [q.1] at v
  contradiction

theorem read {t : Nat} (h : Ready x) (m : mark (run x t)) :
    run x (t+5) 2=(!run x (t+3) 4) ∧
    run x (t+7) 2=(!run x (t+3) 4) ∧
    run x (t+8) 2=(!run x (t+3) 4) ∧ Ready (run x (t+8)) := by
  have z := offer h m
  rw [show t+5=t+3+2 by omega,show t+7=t+3+4 by omega,show t+8=t+3+5 by omega,
    run_add x (t+3) 2,run_add x (t+3) 4,run_add x (t+3) 5,z.2.2.2.2]
  exact ⟨z.echo,z.second,z.last.2,z.reset⟩

theorem choice {t : Nat} (h : Ready x) (m : mark (run x t)) (c : Bool) :
    let y := set (run x (t+3)) c
    run y 2 2=(!c) ∧ run y 4 2=(!c) ∧ run y 5 2=(!c) ∧ Ready (run y 5) := by
  have z := (offer h m).replace c
  exact ⟨z.echo,z.second,z.last.2,z.reset⟩

end Rule30.DoubleRelay.Bobbin.Track.PulsePort
