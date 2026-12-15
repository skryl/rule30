import Rule30.HiddenTileHollyToggleClock

/-! Three independent conditional appends wait behind arbitrary older
six-bit blocks. Every older free bit meets the empty appendant. -/
namespace Rule30.HiddenTile.Holly.Home.Toggle.Span
open Ivy.Fifo (Word line takeOne)

def rule : CTS.Program := ⟨6,by decide,fun i =>
  [[true],[false,true],[true,true],[],[false,true],[false]][i.val]!⟩
def older : Word → Word
  | [] => []
  | d::ds => d::false::false::false::false::false::older ds
def seed (a b c : Bool) (ds : Word) := a::b::c::older ds
def issued (a b c : Bool) := (if a then [true] else []) ++
  (if b then [false,true] else []) ++ (if c then [true,true] else [])
def date (j : Nat) := 3+6*j
def drain (ds : Word) := date ds.length
def source (a b c : Bool) (ds : Word) := line rule (seed a b c ds)
def app (k : Nat) := Ivy.Fifo.table rule (3+k)

variable {a b c d : Bool} {ds tail : Word} {j k : Nat}

theorem older.length (ds : Word) : (older ds).length=6*ds.length := by
  induction ds with
  | nil => rfl
  | cons d ds ih => simp only [older,List.length_cons,ih];omega

theorem source.step (a b c : Bool) (ds : Word) (k : Nat) :
    source a b c ds (k+1)=takeOne (Ivy.Fifo.table rule k) (source a b c ds k) :=
  Ivy.Fifo.tick _ _ _

theorem original (a b c : Bool) (ds : Word) :
    source a b c ds 3=older ds++issued a b c := by
  rw [source.step,source.step,source.step]
  change takeOne [true,true] (takeOne [false,true] (takeOne [true] (seed a b c ds)))=_
  cases a <;> cases b <;> cases c <;> simp [takeOne,seed,issued]

theorem offset (j k : Nat) : Ivy.Fifo.table rule (date j+k)=app k := by
  apply congrArg rule.rules
  apply Fin.ext
  change (date j+k)%6=(3+k)%6
  unfold date
  omega

theorem passage (a b c : Bool) (ds : Word) (j : Nat) (l : j≤ds.length) :
    source a b c ds (date j)=older (ds.drop j)++issued a b c := by
  induction j with
  | zero => exact original a b c ds
  | succ j ih =>
    have h := ih (by omega)
    have m : Ivy.Fifo.table rule (date j)=[] := offset j 0
    rw [List.drop_eq_getElem_cons (show j<ds.length by omega),older] at h
    rw [show date (j+1)=date j+6 by unfold date;omega]
    rw [source.step,source.step,source.step,source.step,source.step,source.step,h,m]
    cases ds[j] <;> simp [takeOne]

theorem released (a b c : Bool) (ds : Word) :
    source a b c ds (drain ds)=issued a b c := by
  rw [drain,passage _ _ _ _ _ (Nat.le_refl _),List.drop_length,older,List.nil_append]

theorem nonempty (a b c : Bool) (ds : Word) (l : k<drain ds) :
    source a b c ds k≠[] := by
  have h (t : Nat) : drain ds≤(source a b c ds t).length+t := by
    induction t with
    | zero =>
      change drain ds≤(seed a b c ds).length+0
      simp [drain,date,seed,older.length];omega
    | succ t ih =>
      rw [source.step]
      generalize source a b c ds t=w at ih ⊢
      cases w with
      | nil => simp at ih;omega
      | cons d w =>
        rw [List.length_cons] at ih
        cases d <;> simp [takeOne] <;> omega
  intro e
  have u := h k
  rw [e,List.length_nil] at u
  omega

end Rule30.HiddenTile.Holly.Home.Toggle.Span
