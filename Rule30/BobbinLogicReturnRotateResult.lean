import Rule30.BobbinLogicReturnRotateMachine

/-! A reusable table would suffice for all running times. Each label
has one pair of initial controllers and two pairs for the intervening
exchanges. The hypothesis is entirely finite for finite programs.
This theorem does not produce a cyclic solution of those equations. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Rotate
open HiddenTile.Ivy.Fifo (Word line)
open Two (Instr)
set_option Elab.async false

variable {Q : Type} {p : Q → Instr Q} {c : Store Q} {m : Between Q}
variable {s : Two.Config Q} {w : Word} {t : Nat}

def tape (c : Store Q) (s : Two.Config Q) := Energy.literal 3 (encode c s).ones

theorem installed (c : Store Q) (s : Two.Config Q) :
    read (tape c s) 0=encode c s := by
  change scan 0 _=_
  exact Energy.install _ _

theorem terminal {f : Store Q} (h : Routes p c m f) (z : Two.stopped p s)
    (e : read w t=encode c s) : ∃u,line source w u=[] := by
  obtain ⟨_,_,r⟩ := stop h z w t e
  exact empty r

theorem complete (h : Routes p c m c) (e : read w t=encode c s)
    (l : Halts (Two.step p) (Two.stopped p) s) : ∃u,line source w u=[] := by
  obtain ⟨n,z⟩ := l
  induction n generalizing s t with
  | zero => exact terminal h z e
  | succ n ih =>
    by_cases a : Two.stopped p s
    · exact terminal h a e
    obtain ⟨k,_,r⟩ := advance h a w t e
    exact ih r z

theorem sound (h : Routes p c m c) (e : read w t=encode c s)
    (l : ∃u,line source w u=[]) : Halts (Two.step p) (Two.stopped p) s := by
  obtain ⟨u,g⟩ := l
  suffices ∀k, u≤t+k → Halts (Two.step p) (Two.stopped p) s from this u (by omega)
  intro k
  induction k generalizing s t with
  | zero =>
    intro b
    have z := silent (show u≤t by omega) g
    rw [e] at z
    exact False.elim (present _ _ _ z)
  | succ k ih =>
    intro b
    by_cases a : Two.stopped p s
    · exact ⟨0,a⟩
    obtain ⟨j,d,r⟩ := advance h a w t e
    obtain ⟨n,z⟩ := ih r (by omega)
    exact ⟨n+1,z⟩

theorem uniform (h : Routes p c m c) (s : Two.Config Q) :
    (∃u,line source (tape c s) u=[]) ↔ Halts (Two.step p) (Two.stopped p) s :=
  ⟨sound h (installed c s),complete h (installed c s)⟩

/-- Standard fall-through counter instructions with a finite label
type. The initial tape contains no depth bound. -/
theorem cm2 {p : Two.CM.Table} {c : Store (Two.CM.Label p)}
    {m : Between (Two.CM.Label p)} (h : Routes (Two.CM.program p) c m c)
    (s : Two.CM.State) :
    (∃u,line source (tape c (Two.CM.start p s)) u=[]) ↔ Two.CM.Terminates p s :=
  (uniform h _).trans ((Two.CM.correct p s).trans (Two.CM.partialRun p s))

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Rotate
