import Rule30.HiddenTileWillowPair

/-! Unboundedly many successive operations. Each child can
change the state read by the remaining physical program. -/
namespace Rule30.HiddenTile.Willow
open Recurrent (frame frame_add)
open Two.Feedback.Five (Held)
open Fir (view)

def rack : List Job → Row → Row
  | [],y => y
  | q::qs,y => q.make (rack qs y)
def eval : List Job → Slot → Slot
  | [],i => i
  | q::qs,i => eval qs (q.pass i)
def On (x : Row) (i : Slot) (qs : List Job) (y : Row) := Held x (rack qs y) (encode i)
def atTurn (x : Row) (n : Nat) := frame x (32*n)
def mark (x : Row) (n : Nat) := occupied (observe (atTurn x n))

variable {x y : Row} {i : Slot} {q : Job} {qs ps : List Job}

theorem atTurn.actual (x : Row) (n : Nat) : atTurn x n=view (run x (416*n)) (-192*↑n) := by
  funext j
  rw [atTurn,frame,view,show 13*(32*n)=416*n by omega]
  congr 1;omega

theorem atTurn.step (x : Row) (n : Nat) : atTurn x (n+1)=frame (atTurn x n) 32 := by
  rw [atTurn,atTurn,Nat.mul_succ,frame_add]

theorem atTurn.advance (x : Row) (n : Nat) : atTurn x (n+1)=atTurn (frame x 32) n := by
  rw [atTurn,atTurn,Nat.mul_succ,Nat.add_comm,frame_add]

theorem On.start (g : On x i (q::qs) y) : Start x i q (rack qs y) := g

theorem On.step (g : On x i (q::qs) y) : On (frame x 32) (q.pass i) qs y := g.start.step

theorem On.after (g : On x i (ps++qs) y) :
    On (atTurn x ps.length) (eval ps i) qs y := by
  induction ps generalizing x i with
  | nil => simpa [atTurn,eval,Recurrent.frame_zero] using g
  | cons a ps ih =>
    rw [List.cons_append] at g
    rw [List.length_cons,atTurn.advance,eval]
    exact ih g.step

theorem On.done (g : On x i qs y) :
    Held (atTurn x qs.length) y (encode (eval qs i)) :=
  (On.after (qs:=[]) (ps:=qs) (by simpa using g : On x i (qs++[]) y))

theorem On.report (g : On x i (ps++q::qs) y) :
    Event (observe (atTurn x ps.length)) q.datum ∧
    (mark x ps.length ↔ q.datum=true) :=
  ⟨g.after.start.raw,g.after.start.raw.value⟩

theorem eval.append (ps qs : List Job) (i : Slot) :
    eval (ps++qs) i=eval qs (eval ps i) := by
  induction ps generalizing i with
  | nil => rfl
  | cons a ps ih => rw [List.cons_append,eval,eval,ih]

theorem On.stored (g : On x i (ps++qs) y) :
    let z := atTurn x ps.length
    z 4=older (eval ps i) ∧ z 7=newer (eval ps i) := cells g.after

theorem On.second (g : On x i (ps++push true::qs) y) :
    let z := atTurn x ps.length
    z 7=atTurn x (ps.length+1) 4 ∧ atTurn x (ps.length+1) 7=true := by
  have a := g.after.start.shift
  rw [atTurn.step]
  exact ⟨a.1.symm,a.2.mpr (g.report.2.mpr rfl)⟩

end Rule30.HiddenTile.Willow
