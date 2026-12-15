import Rule30.WatchHeadCycleRow

/-!
A passive reader checks each complete tape in the moving band. The
elapsed time to the next one uses only the row, not the input tape.
The two-cell alarm uses none of these addresses or durations.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Cycle
open FirstMark (Input tape)
open Pulse (Word)
open CTS (next halted)

def wait (x : Row) (j : Nat) (b : Bool) (w : Word) :=
  skip j b+2^(limit (j+3) w)*body (if b then entry x (phase prog j) else [])

def Move (k : Input) (n t : Nat) :=
  let c := boardOf k
  ∃ j b w, c.parse (c.row n) j (b::w)=true ∧ t=wait (c.row n) j b w

theorem observed (k : Input) {n j : Nat} {b : Bool} {w : Word}
    (a : (boardOf k).E+n=launch j (b::w)) (t : Nat) :
    Move k n t ↔ t=cost prog j b w := by
  have g : wait ((boardOf k).row n) j b w=cost prog j b w := by
    rw [wait,commands,cost,production]
  constructor
  · rintro ⟨d,h,u,f,rfl⟩
    obtain ⟨rfl,e⟩ := ((boardOf k).parsed a ..).mp f
    obtain ⟨rfl,rfl⟩ := List.cons.inj e
    exact g
  rintro rfl
  exact ⟨j,b,w,((boardOf k).parsed a ..).mpr ⟨rfl,rfl⟩,g.symm⟩

theorem moveState {k : Input} {n : Nat} {s : CTS.Config prog}
    (a : (boardOf k).State s n) :
    ((∃ t, Move k n t) ↔ ¬halted s) ∧
    ∀ t, Move k n t → 0<t ∧ (boardOf k).State (CTS.next s) (n+t) := by
  obtain ⟨j,u,e⟩ := a
  cases s with
  | mk i w =>
    dsimp only at u e ⊢
    subst i
    cases w with
    | nil =>
      have no (t : Nat) : ¬Move k n t := by
        rintro ⟨l,b,w,z,_⟩
        have := (((boardOf k).parsed e ..).mp z).2
        contradiction
      simp [no,halted]
    | cons b w =>
      refine ⟨⟨fun _ => by simp [halted],fun _ => ⟨_,(observed k e _).mpr rfl⟩⟩,?_⟩
      intro t z
      rw [(observed k e _).mp z]
      refine ⟨(crossed ..).1,j+3,?_,?_⟩
      · apply Fin.ext
        exact rotation prog j
      rw [←Nat.add_assoc,e,(crossed ..).2]
      cases b <;> simp [CTS.next,production]

def firstDelay : Input → Nat
  | .i => 305
  | .iz | .ii => 2433
  | .blank => 0
  | _ => 3

theorem firstStep (k : Input) (h : tape k≠[]) : Move k 0 (firstDelay k) := by
  suffices ∀ b w, tape k=b::w → firstDelay k=cost prog 0 b w by
    cases g : tape k with
    | nil => contradiction
    | cons b w =>
      exact (observed k (j:=0) (b:=b) (w:=w) (by change launch 0 (tape k)+0=_; rw [g];rfl) _).mpr
        (this b w g)
  cases k <;> simp [tape] <;> intros <;> subst_vars <;> rfl

theorem reading (k : Input) (h : tape k≠[]) :
    (boardOf k).State (source (tape k) 1) (firstDelay k) := by
  have z : (boardOf k).State (source (tape k) 0) 0 := (boardOf k).start rfl
  simpa only [Nat.zero_add] using ((moveState z).2 _ (firstStep k h)).2

theorem label (k : Input) (h : tape k≠[]) :
    (boardOf k).Mark 2 1 ((boardOf k).row (firstDelay k)) ↔ yes k=true := by
  change (boardOf k).Mark goal.prog.size goal.mark.val _ ↔ _
  rw [←(boardOf k).mark (p:=goal) (reading k h)]
  exact ⟨fun g => (classification k).mp ⟨1,g⟩,second k⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Cycle
