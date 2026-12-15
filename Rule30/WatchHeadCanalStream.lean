import Rule30.WatchHeadCanalKey
import Rule30.CompassQueueFastRaw

/-!
Another interpretation of the same header, using the raw Queue shape
[1,3]. Its appendants are 1 and 101. The positive tape never empties,
so arbitrarily many genuine commands can complete while the first
packet is in flight. The first mark still occurs at step one.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Stream
open FirstMark (Input tape)

def prog : CTS.Program :=
  ⟨2,by decide,fun i => if i.val=0 then [true] else [true,false,true]⟩

def goal : Plan.Target where
  prog := prog
  mark := ⟨1,by decide⟩
  width := 3
  expands := by decide
  fits := by intro i;change (if i.val=0 then [_] else [_,_,_]).length≤3;split <;> simp

def marked (w : List Bool) := Halts CTS.next goal.marked (CTS.initial prog w)

theorem loaded (n : Nat) (k : Input) : (sender n k).Loaded prog := by
  rw [Fast.Clock.Loaded,show Fast.raw prog=Queue.data FirstMark.prog by
    rw [FirstMark.commands];decide +kernel]
  exact table _ _

theorem reader (n : Nat) (k : Input) : marked (tape k) ↔
    ∃ i, (sender n k).RawReport (Fast.shape prog) 1 i 0 :=
  (sender n k).rawObserver (p:=goal) (loaded n k) rfl

private theorem dark (w : List Bool) (h : true∉w) : ¬marked w := by
  rintro ⟨i,g⟩
  suffices t : ∀ (c : CTS.Config prog) (j : Nat), true∉c.tape →
      ¬goal.marked (iterateSource CTS.next c j) from t _ i h g
  intro c j
  induction j generalizing c with
  | zero => exact fun r m => r (List.mem_of_mem_head? m.2)
  | succ j ih =>
    intro r
    apply ih
    rw [CTS.next]
    split
    · exact r
    rename_i b u e
    simp [e] at r
    cases b <;> simp_all

theorem exact (n : Nat) (w : List Bool) (h : w.length≤1) :
    Watched.alarm.eventually ((code n).row w) ↔ marked w := by
  rw [placed]
  match w with
  | [] => exact iff_of_false (blank n) (dark [] (by simp))
  | [false] => exact iff_of_false (zero n) (dark _ (by simp))
  | [true] => exact ⟨fun _ => ⟨1,rfl,rfl⟩,fun _ => ⟨_,(first n).1⟩⟩
  | _::_::_ => simp at h

def source : Nat → CTS.Config prog
  | 0 => CTS.initial prog [true]
  | i+1 => CTS.next (source i)

theorem generated (n : Nat) :
    ¬goal.marked (source 0) ∧ goal.marked (source 1) ∧
    (sender n .i).RawMove (Fast.shape prog) ((sender n .i).row 0) 49 ∧
    (sender n .i).Mark 2 1 ((sender n .i).row 49) ∧
    Rightmost ((sender n .i).row 49) ((sender n .i).row 33) (site n+52) ∧
    run (board n [true]) 196 (site n+248)=false := by
  refine ⟨fun h => (by decide : (0:Nat)≠1) (congrArg Fin.val h.1),⟨rfl,rfl⟩,?_,
    (Canal.generated n).2⟩
  exact ((sender n .i).rawMove (loaded n .i) (n:=0) (j:=0)
    (b:=true) (w:=[]) rfl 49).mpr rfl

def spaced : List Bool → Prop
  | [] => True
  | true::w => spaced w
  | false::w => w.head?=some true ∧ spaced w

private theorem append {w v : List Bool} (h : spaced w) (p : spaced v) : spaced (w++v) := by
  induction w with
  | nil => exact p
  | cons a w ih =>
    cases a with
    | false =>
      rw [spaced] at h
      rw [List.cons_append,spaced]
      refine ⟨?_,ih h.2⟩
      cases w with
      | nil => simp at h
      | cons b u => exact h.1
    | true => exact ih h

theorem live (i : Nat) : ¬CTS.halted (source i) ∧ spaced (source i).tape := by
  induction i with
  | zero => exact ⟨by unfold CTS.halted;decide +kernel,True.intro⟩
  | succ i ih =>
    rw [source,CTS.halted,CTS.next]
    split
    · exact False.elim (ih.1 (by assumption))
    rename_i a w g
    obtain ⟨_,e⟩ := ih
    rw [g] at e
    cases a with
    | false =>
      rw [spaced] at e
      exact ⟨fun f => by change w=[] at f;simp [f] at e,e.2⟩
    | true =>
      have p : ∀ i : Fin prog.size, prog.rules i≠[] ∧ spaced (prog.rules i) := by
        intro j
        change (if j.val=0 then [true] else [true,false,true])≠[] ∧
          spaced (if j.val=0 then [true] else [true,false,true])
        split <;> simp [spaced]
      exact ⟨fun f => (p _).1 (List.append_eq_nil_iff.mp f).2,append e (p _).2⟩

theorem writes (i : Nat) :
    (source i).tape.head?=some true ∨ (source (i+1)).tape.head?=some true := by
  obtain ⟨a,b⟩ := live i
  rw [source,CTS.next]
  cases e : (source i).tape with
  | nil => exact False.elim (a e)
  | cons h w =>
    cases h with
    | true => exact .inl rfl
    | false =>
      rw [e,spaced] at b
      exact .inr b.1

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Stream
