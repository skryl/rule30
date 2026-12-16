import Rule30.MovingReelSpoolRoute

/-!
An additional symbol marks the end of every pass, regardless of
the final phase. The first nonempty even frame is the terminator
exactly when the pass emits no letters.
-/
namespace Rule30.MovingReel.Spool
open DoubleRelay.Bobbin.Track (Alphabet)

variable {α : Type} (a : Alphabet α)

def alphabet : Alphabet (Option α) where
  n := a.n+1
  id := fun x=>x.elim a.n a.id
  bound := by
    intro x
    cases x with
    | none => exact Nat.lt_succ_self _
    | some x => exact Nat.lt_succ_of_lt (a.bound x)
  inj := by
    intro x y h
    cases x with
    | none =>
      cases y with
      | none => rfl
      | some y => exact False.elim (Nat.ne_of_gt (a.bound y) h)
    | some x =>
      cases y with
      | none => exact False.elim (Nat.ne_of_lt (a.bound x) h)
      | some y => exact congrArg some (a.inj _ _ h)
  all := none::a.all.map some
  complete := by intro x;cases x <;> simp [a.complete]

def finish (w : Frames α) : Frames (Option α) :=
  w.map (Option.map some)++[some none,some none]

def install (v : List α) (w : Frames α) := row (alphabet a) (finish (archive v++w))
def output (z : Row) (n : Nat) := stream (alphabet a) z n
def accepts (z : Row) := ∃n,output a z n=[none]

variable {w : Frames α} {v u : List α} {i n : Nat} {z : Row}

theorem terminal (w : Frames α) (b : Bool) :
    select b (finish w)=(select b w).map some++[none] := by
  induction w generalizing b with
  | nil => cases b <;> rfl
  | cons x w ih =>
    rw [finish,List.map_cons,List.cons_append,←finish,select,select,ih]
    cases x <;> cases b <;> rfl

theorem enough (v : List α) (w : Frames α) (l : (finish (archive v++w)).length≤n) :
    output a (install a v w) n=(select false w).map some++[none] := by
  rw [output,install,decoded _ l,terminal,archived]

theorem longer {β : Type} (f : Nat → Option β) (b : Bool) (i n k : Nat) :
    ∃r,gather f b i (n+k)=gather f b i n++r := by
  induction n generalizing b i with
  | zero => exact ⟨gather f b i k,by simp [gather]⟩
  | succ n ih =>
    obtain ⟨r,h⟩ := ih (!b) (i+1)
    exact ⟨r,by rw [Nat.succ_add,gather,gather,h,List.append_assoc]⟩

theorem verdict (v : List α) (w : Frames α) :
    accepts a (install a v w) ↔ select false w=[] := by
  let m := (finish (archive v++w)).length
  constructor
  · rintro ⟨n,g⟩
    obtain ⟨r,h⟩ := longer (read (alphabet a) (install a v w)) false 0 n m
    have d : output a (install a v w) (n+m)=output a (install a v w) n++r := h
    rw [enough a _ _ (by omega),g] at d
    cases e : select false w with
    | nil => rfl
    | cons x u => simp [e] at d
  intro e
  exact ⟨m,by rw [enough a _ _ (Nat.le_refl _),e];rfl⟩

theorem arity (v : List α) : (archive v).length=2*v.length+2 := by
  induction v with
  | nil => rfl
  | cons x v ih => simp [archive,ih];omega

theorem old (v : List α) (w : Frames α) (p : i≤v.length) :
    read (alphabet a) (install a v w) (2*i+1)=(v[i]?).map some := by
  have l : 2*i+1<((archive v++w).map (Option.map some)).length := by
    rw [List.length_map,List.length_append,arity];omega
  rw [install,readRow,finish,List.getElem?_append_left l,List.getElem?_map,←original v w p]
  cases (archive v++w)[2*i+1]? with
  | none => rfl
  | some x => cases x <;> rfl

end Rule30.MovingReel.Spool
