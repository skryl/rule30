import Rule30.BobbinLogicTailArrivalExchange

/-! Joint normalized controller returns suffice for two-counter
computations with no runtime bound in the binary source encoding. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Arrival.Exchange
open HiddenTile.Ivy.Fifo (line)
open Rotate (Store Between)
set_option Elab.async false

variable {Q : Type}

def Cycles (p : Q → Two.Instr Q) (c : Store Q) (m : Between Q) :=
  (∀q b,Fits (Rotate.code (Rotate.first (p q))) (c q) b (Rotate.enter (p q) (m q b))) ∧
  (∀q b d,p q≠.halt →
    Fits (Rotate.code (Rotate.second (p q))) (m q b) d (c (Rotate.resume q (p q) b d)))

variable {p : Q → Two.Instr Q} {c : Store Q} {m : Between Q} {s : Two.Config Q}

theorem relaxed (h : Rotate.Routes p c m c) : Cycles p c m :=
  ⟨fun q b => original (h.1 q b),fun q b d z => original (h.2 q b d z)⟩

theorem stop (h : Cycles p c m) (z : Two.stopped p s) : drains (Rotate.encode c s) := by
  have u := run (k:=Rotate.first (p s.pc)) s.x s.y (h.1 s.pc (Rotate.test s.x))
  unfold Two.stopped at z
  rw [z] at u
  exact u.complete ⟨0,rfl⟩

theorem advance (h : Cycles p c m) (a : ¬Two.stopped p s) :
    Ahead (Rotate.encode c s) (Rotate.encode c (Two.step p s)) 2 := by
  rcases s with ⟨q,x,y⟩
  change p q≠.halt at a
  have l := run (k:=Rotate.first (p q)) x y (h.1 q (Rotate.test x))
  have r (z n : Nat) := run (k:=Rotate.second (p q)) z n
    (h.2 q (Rotate.test x) (Rotate.test z) a)
  simp only [Two.step]
  cases e : p q with
  | halt => contradiction
  | incX j =>
    rw [e] at l r
    exact l.thenStep (r y x)
  | incY j =>
    rw [e] at l r
    exact l.thenStep (r (y+1) x)
  | decX j k =>
    rw [e] at l r
    cases x <;> exact l.thenStep (r y _)
  | decY j k =>
    rw [e] at l r
    cases y with
    | zero => exact l.thenStep (r 0 x)
    | succ y => exact l.thenStep (r (y+1) x)

theorem sound (h : Cycles p c m) (k : Nat) (e : Empty (Rotate.encode c s) k) :
    Halts (Two.step p) (Two.stopped p) s := by
  induction k using Nat.strongRecOn generalizing s with
  | ind k ih =>
    by_cases z : Two.stopped p s
    · exact ⟨0,z⟩
    obtain ⟨l,g⟩ := (advance h z).sound k e
    obtain ⟨n,f⟩ := ih (k-2) (by omega) g
    exact ⟨n+1,f⟩

theorem uniform (h : Cycles p c m) (s : Two.Config Q) :
    (∃i,line source (Rotate.tape c s) i=[]) ↔ Halts (Two.step p) (Two.stopped p) s := by
  rw [Fifo.halt]
  change drains (read (Rotate.tape c s) 0) ↔ _
  rw [Rotate.installed]
  constructor
  · rintro ⟨k,e⟩
    exact sound h k e
  rintro ⟨n,e⟩
  induction n generalizing s with
  | zero => exact stop h e
  | succ n ih =>
    by_cases z : Two.stopped p s
    · exact stop h z
    exact (advance h z).complete (ih _ e)

theorem cm2 {p : Two.CM.Table} {c : Store (Two.CM.Label p)}
    {m : Between (Two.CM.Label p)} (h : Cycles (Two.CM.program p) c m)
    (s : Two.CM.State) :
    (∃u,line source (Rotate.tape c (Two.CM.start p s)) u=[]) ↔ Two.CM.Terminates p s :=
  (uniform h _).trans ((Two.CM.correct p s).trans (Two.CM.partialRun p s))

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Arrival.Exchange
