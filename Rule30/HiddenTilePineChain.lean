import Rule30.HiddenTilePineQueue

/-! Iterate the gate. Each stage consumes a newly generated
Queue mark. Its output bit enters the next stage on the same
unedited Rule 30 orbit. No output enters the installation. -/
namespace Rule30.HiddenTile.Pine
open Fir (view)

abbrev Job := Bool × Bool
def update (s : Bool) (e : Job) := (s ^^ e.1) && e.2
def result (s : Bool) : List Job → Bool
  | [] => s
  | e::es => result (update s e) es

def elapsed (k : Nat) := 9815*k
def atSite (j : Int) (k : Nat) := j-7156*↑k
def line (j : Int) : List Job → Row → Row
  | [], y => y
  | e::es, y => prepare j e.1 e.2 (line (j-7156) es y)
def State (x : Row) (j : Int) (s : Bool) (es : List Job) (y : Row) :=
  x j=s ∧ Below x j (line j es y)

variable {x y : Row} {s b c : Bool} {j : Int} {as es : List Job} {e : Job}

theorem result_append (s : Bool) (as es : List Job) :
    result s (as++es)=result (result s as) es := by
  induction as generalizing s with
  | nil => rfl
  | cons e as ih => rw [List.cons_append,result,result,ih]

theorem State.entry (g : State x j s (e::es) y) :
    Entry x j s e.1 e.2 (line (j-7156) es y) := g

theorem State.next (g : State x j s (e::es) y) :
    State (run x 9815) (j-7156) (update s e) es y := g.entry.output

theorem elapsed_succ (k : Nat) : elapsed (k+1)=9815+elapsed k := by unfold elapsed;omega

theorem atSite_succ (j : Int) (k : Nat) : atSite j (k+1)=atSite (j-7156) k := by
  unfold atSite;omega

theorem State.after (g : State x j s (as++es) y) :
    State (run x (elapsed as.length)) (atSite j as.length) (result s as) es y := by
  induction as generalizing x s j with
  | nil =>
    rw [List.length_nil,atSite,Int.natCast_zero,Int.mul_zero,Int.sub_zero]
    exact g
  | cons e as ih =>
    rw [List.cons_append] at g
    rw [List.length_cons,elapsed_succ,atSite_succ,result,run_add]
    exact ih g.next

theorem State.finish (g : State x j s es y) :
    let z := run x (elapsed es.length)
    let i := atSite j es.length
    z i=result s es ∧ Below z i y := by
  have h : State x j s (es++[]) y := by rwa [List.append_nil]
  exact h.after

theorem State.handoff (g : State x j s (as++es) y) :
    run x (elapsed as.length) (atSite j as.length)=result s as := g.after.1

def stage (x : Row) (j : Int) (n : Nat) :=
  view (run x (elapsed n+5492)) (atSite j n-7157)

theorem State.ready (g : State x j s (as++e::es) y) :
    Ready (stage x j as.length) (result s as ^^ e.1) e.2
      (view (line (atSite j as.length-7156) es y) (atSite j as.length-7157)) := by
  rw [stage,run_add]
  exact g.after.entry.ready

theorem State.transfer (g : State x j s (as++e::es) y) :
    let t := elapsed as.length
    let h := atSite j as.length
    let q := reader e.2
    let z := stage x j as.length
    run x (t+9815) (h-7156)=true ↔ (run x t h ^^ e.1)=true ∧
      q.Mark 3 2 (Ruler.frame z (2*Rotor.Front.Pair.Compass.Queue.Flare.Retry.last false e.2)) := by
  dsimp only
  rw [g.ready.mark,g.handoff,run_add,g.after.next.1,update,Bool.and_eq_true]

theorem State.intervene (g : State x j s (as++es) y) (u : Bool) :
    State (Register.set (run x (elapsed as.length)) (atSite j as.length) u)
      (atSite j as.length) u es y := by
  constructor
  · simp [Register.set]
  intro i hi
  rw [Register.set,if_neg (by omega),g.after.2 _ hi]

end Rule30.HiddenTile.Pine
