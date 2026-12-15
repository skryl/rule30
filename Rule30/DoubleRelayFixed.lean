import Rule30.DoubleRelayFoldLocal

/-!
Lift the Fold machine through arbitrary insertions of transparent
records. An insertion contributes positive physical time and no new
external write. A marked suffix is always the actual suffix of the
current physical bank.
-/
namespace Rule30.Two.Feedback.Five.Watch.Fold.Fixed
open Wire (Tape At flow)

def Clear (ds : Tape) := ∀ q,flow ds q=q

inductive Fit : Tape → Tape → Prop
  | stop : Fit [] []
  | digit {ds es : Tape} {d : OutPort.Digit} (h : Fit ds es) : Fit (d::ds) (d::es)
  | extra {ds es pad : Tape} (c : Clear pad) (h : Fit ds es) : Fit ds (pad++es)

variable {m n r : Nat} {q : Bool} {ds es pad src : Tape} {x : Row} {d : OutPort.Digit}

theorem Clear.join (a : Clear ds) (b : Clear es) : Clear (ds++es) :=
  fun q => by rw [joined,a q,b q]

theorem Clear.repeat (a : Clear ds) (n : Nat) (b : Clear es) : Clear (copies ds n es) :=
  fun q => by rw [steady ds a,b q]

theorem Fit.flow (h : Fit ds es) (q : Bool) : Wire.flow es q=Wire.flow ds q := by
  induction h generalizing q with
  | stop => rfl
  | digit _ ih => rw [Wire.flow,Wire.flow,ih]
  | extra c _ ih => rw [joined,c q,ih]

theorem Fit.prefix (h : Fit ds es) (us : Tape) : Fit (us++ds) (us++es) := by
  induction us with
  | nil => exact h
  | cons _ _ ih => exact .digit ih

theorem Fit.same (ds : Tape) : Fit ds ds := by
  simpa using (Fit.prefix .stop ds)

theorem Fit.pop (h : Fit (d::ds) es) :
    ∃ left right : Tape, Clear left ∧ es=left++d::right ∧ Fit ds right := by
  generalize z : d::ds=src at h
  induction h with
  | stop => contradiction
  | @digit xs ys v h =>
    cases z
    exact ⟨[],ys,fun _ => rfl,rfl,h⟩
  | @extra xs ys pad c h ih =>
    obtain ⟨l,r,a,b,g⟩ := ih z
    exact ⟨pad++l,r,c.join a,by rw [b,List.append_assoc],g⟩

theorem Fit.records (h : Fit ds es) (u : Tape) (n : Nat) :
    Fit (copies u n ds) (copies u n es) := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih.prefix u

theorem split (u : Tape) (n r : Nat) (es : Tape) :
    copies u (n+r) es=copies u n (copies u r es) := by
  induction n with
  | zero => rw [Nat.zero_add];rfl
  | succ n ih => rw [Nat.succ_add,copies,copies,ih]

theorem Fit.fit (h : Fit ds es) (c : Clear pad) (l : n≤r) :
    Fit (copies pad n ds) (copies pad r es) := by
  have e : copies pad (r-n) es=copies pad (r-n) []++es := by
    generalize r-n=k
    induction k with
    | zero => rfl
    | succ k ih => rw [copies,copies,ih,List.append_assoc]
  rw [show r=n+(r-n) by omega,split,e]
  exact (Fit.extra (c.repeat _ (fun _ => rfl)) h).records _ _

def Padded (m : Nat) (x : Row) (ds : Tape) (q : Bool) :=
  ∃ es : Tape, At m x es q ∧ Fit ds es

theorem Padded.result (h : Padded m x ds q) :
    Window.alarm.eventually x ↔ flow ds q=true := by
  obtain ⟨_,a,b⟩ := h
  rw [a.report.ever,b.flow]

theorem Padded.advance (h : Padded m x (d::ds) q) :
    ∃ t : Nat, 0<t ∧ Padded m (run x t) ds (OutPort.sign d q) ∧
      ∀ j<t, ¬Window.alarm.fires (run x j) := by
  obtain ⟨es,a,b⟩ := h
  obtain ⟨l,r,c,g,v⟩ := b.pop
  rw [g] at a
  have u := consume a
  rw [c q] at u
  refine ⟨13*l.length+13,by omega,⟨r,by rw [run_add];exact u.next,v⟩,?_⟩
  intro j hj
  exact a.wait _ (by rw [List.length_append,List.length_cons];omega)

end Rule30.Two.Feedback.Five.Watch.Fold.Fixed
