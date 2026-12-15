import Rule30.ForwardLoomRecordInterval

/-! Every script prefix has a first discrepancy at a specified
moving site. Its time contains the accumulated score. Its neighbor
contains the current state. -/
namespace Rule30.ForwardLoom.Balance
open Weave
open Scale (expand)
open Ruler (frame)

private theorem trim (x : Row) (j : Int) (p : Nat) (a d : List Block) :
    Cold x j p (a++d) → Cold x j p a := by
  induction a generalizing j p with
  | nil => intro;trivial
  | cons b a ih => exact fun h => ⟨h.1,ih _ _ h.2⟩

theorem append (w v : Script) : expand (w++v)=expand w++expand v := by
  induction w with
  | nil => simp [expand]
  | cons a w ih => cases a <;> simp [expand,ih]

theorem unchanged (w : Script) (b : Bool) : value (expand w) b=value w b := by
  induction w generalizing b with
  | nil => rfl
  | cons a w ih =>
    cases a with
    | none => exact ih (!b)
    | some c =>
      have h (n : Nat) : value (List.replicate n (some c)++expand w) b=value (expand w) b := by
        induction n with
        | zero => rfl
        | succ n q => rw [List.replicate_succ,List.cons_append,value,update,q]
      rw [expand,h,ih,value,update]

def location (j : Int) (w : Script) := j-↑(width (program (expand w)))
def background (w : Script) (u : Nat) := (pair (17+offset (program (expand w))+u)).testBit 0

def Pulse (x : Row) (j : Int) (w : Script) (t : Nat) (b : Bool) :=
  (∀ u<t,frame x u (location j w)=background w u) ∧
    frame x t (location j w)=false ∧ background w t=true ∧
    frame x t (location j w+1)=(!b)

theorem pulse {x : Row} {w u v : Script} {k : Nat} {s : Bool}
    (h : Setup x w k) (e : x (Scale.pin w)=s) (a : w=u++v) :
    Pulse x (Scale.start w) u (Weave.base (expand u)+918*score u s+wait (value u s))
      (value u s) := by
  have f : Loaded x (Scale.start w) (closed (expand u++expand v)) := by
    rw [←append,←a]
    exact ⟨trim _ _ _ _ _ h.1.1,h.1.2⟩
  have g := history f e
  dsimp only at g
  rw [Scale.tally,unchanged,show 34*(27*score u s)=918*score u s by omega] at g
  have l : Loaded x (Scale.start w) (program (expand u)) := by
    rw [closed,program,List.flatMap_append,List.append_assoc] at f
    exact ⟨trim _ _ _ _ _ f.1,f.2⟩
  have q := l.first e
  rw [(read _ _).2,Scale.tally,unchanged,show 34*(27*score u s)=918*score u s by omega] at q
  exact ⟨q.1,q.2.1,q.2.2,g⟩

end Rule30.ForwardLoom.Balance
