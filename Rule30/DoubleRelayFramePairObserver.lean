import Rule30.DoubleRelayFramePairTag

/-!
The same observer applies to all prefix tasks and to every old
Fold frame. Its only inputs are the row and the initial head.
-/
namespace Rule30.Two.Feedback.Five.Watch.Fold.Pair
open Wire (At Tape site flow)
open Frame (Role)

def Task.body : Task → Tape
  | .turn => [0,2,0,0,0]
  | .bias b l => [0,0,Fixed.digit l,Fixed.digit b,0]
  | _ => unit

def Task.record (u : Task) := mark u.role true++u.body

def say (x : Row) (s : Int) :=
  if special x s then (task (Frame.read x s)).emit (x s)
  else (Frame.say x s).map item

def stop (x : Row) (s : Int) := special x s=false ∧ Frame.read x s=.judge

set_option maxRecDepth 2500 in
inductive Observed : Row → Int → Nat → List Item → Prop where
  | done {x s} (h : stop x s) : Observed x s 1 (say x s)
  | step {x s n rs} (h : ¬stop x s)
      (next : Observed (run x 143) (s-99) n rs) :
      Observed x s (n+1) (say x s++rs)

variable {m n l : Nat} {x : Row} {s : Int} {rs vs : List Item} {q : Bool}
variable {r : Role} {p : List Role} {u : Task} {ds : Tape}

theorem Observed.unique (h : Observed x s n rs) (g : Observed x s l vs) :
    n=l ∧ rs=vs := by
  induction h generalizing l vs with
  | done e =>
    cases g with
    | done _ => exact ⟨rfl,rfl⟩
    | step d _ => contradiction
  | step e _ ih =>
    cases g with
    | done _ => contradiction
    | step _ z =>
      obtain ⟨rfl,rfl⟩ := ih z
      exact ⟨rfl,rfl⟩

theorem cost (u : Task) : u.record.length=11 := by cases u <;> rfl

theorem effect (u : Task) (q : Bool) : flow u.record q=u.act q := by
  rw [Task.record,joined,clear _ _ q]
  cases u with
  | bias b l => cases b <;> cases l <;> cases q <;> rfl
  | _ => cases q <;> rfl

theorem length (x y : Tape) (e : x.length=11) :
    (x++y).length=11+y.length := by rw [List.length_append,e]

theorem drift (m : Nat) (u : Task) (ds : Tape) :
    site m (u.record++ds).length-99=site m ds.length := by
  rw [length _ _ (cost _)]
  unfold site Window.center
  omega

theorem move (h : At m x (u.record++ds) q) :
    At m (run x 143) ds (u.act q) := by
  have e := consume h
  rw [cost,effect] at e
  exact e

theorem active (h : At m x (u.record++ds) q) :
    let s := site m (u.record++ds).length
    ¬stop x s ∧ say x s=u.emit q := by
  have d := h.bit
  rw [Task.record,List.append_assoc] at h
  have a := identify h
  dsimp only [say,stop]
  rw [Task.record,List.append_assoc] at d ⊢
  simp only [a.1,a.2,d,retraction,if_true]
  simp

theorem passive (h : At m x (Frame.deck (r::p)) q) :
    let s := site m (Frame.deck (r::p)).length
    (stop x s ↔ Frame.read x s=.judge) ∧ say x s=(Frame.say x s).map item := by
  rw [Frame.expansion,←ordinary] at h ⊢
  have a := identify h
  dsimp only [stop,say]
  rw [a.2];simp

theorem legacy {word : List Blocks.Report} (w : p.length=n) (h : At m x (Frame.deck p) q)
    (v : Frame.Observed x (site m (Frame.deck p).length) n word) :
    Observed x (site m (Frame.deck p).length) n (word.map item) := by
  induction p generalizing x q word n with
  | nil => have := v.positive;rw [List.length_nil] at w;omega
  | cons r p ih =>
    have a := passive h
    rw [List.length_cons] at w
    cases v with
    | done d =>
      rw [←a.2]
      exact .done (a.1.mpr d)
    | step d e =>
      rw [List.map_append,←a.2]
      apply Observed.step (fun b => d (a.1.mp b))
      rw [Frame.drift] at e ⊢
      exact ih (Nat.succ.inj w) (Frame.next h) e

end Rule30.Two.Feedback.Five.Watch.Fold.Pair
