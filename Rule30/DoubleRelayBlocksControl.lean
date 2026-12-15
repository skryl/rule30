import Rule30.DoubleRelayBlocksSensors

/-!
The controller reads one guarded bit at the start of an activated
group and uses a finite representative for its five instructions.
The output for each instruction includes the current label, the raw
DEC result if relevant, and the label actually selected next.
-/
namespace Rule30.Two.Feedback.Five.Watch.Fold.Blocks
open Wire (Tape At flow site)
open Fixed (Bits)

abbrev Report := Label × Option Bool × Label

def sample (k : Part) (q : Bool) (n : Nat) : List Report :=
  (List.range n).map fun i => dispatch (k.during q i)

def labels : List Part → Bool → List Report
  | [],_ => []
  | k::ks,q => sample k q k.steps++labels ks (k.out q)

def Token.emit (o : Token) (q : Bool) : List Report :=
  match o with
  | .use k => sample k q k.steps
  | _ => []

def history : Path → Row → Int → List Report
  | [],_,_ => []
  | o::p,x,s => o.emit (x s)++history p (run x (13*o.tape.length)) (s-9*o.tape.length)

theorem actuation {m : Nat} {p : Path} {x : Row} {q : Bool} (h : At m x (stream p) q) :
    history p x (site m (stream p).length)=labels (roles p) q := by
  induction p generalizing x q with
  | nil => rfl
  | cons o p ih =>
    have u := h.bit
    rw [expand] at h
    have a := ih (consume h)
    have e : site m (stream (o::p)).length-9*↑o.tape.length=site m (stream p).length := by
      rw [expand,List.length_append];unfold site Window.center;omega
    rw [history,u,e,a]
    cases o with
    | hear b => rw [show (Token.hear b).tape=header b from rfl,transparent b q];rfl
    | idleY => rw [show Token.idleY.tape=unit from rfl,unitBit];rfl
    | idleX => rw [show Token.idleX.tape=back from rfl,backBit];rfl
    | use k => rw [show (Token.use k).tape=k.block from rfl,k.change];rfl

inductive Program : State → List Report → State → Prop
  | done (s : State) : Program s [] s
  | step {s z : State} {rs : List Report} (l : ¬stopped table s)
      (h : Program (Two.step table s) rs z) : Program s (dispatch s::rs) z

theorem Program.join {a b c : State} {xs ys : List Report} (h : Program a xs b)
    (e : Program b ys c) : Program a (xs++ys) c := by
  induction h with
  | done => exact e
  | step l _ ih => exact .step l (ih e)

theorem during (k : Part) (q : Bool) (n : Nat) (e : n≤k.steps) :
    Program (k.start q) (sample k.tiny q n) (k.during q n) := by
  induction n with
  | zero => exact .done _
  | succ n ih =>
    have l : n<k.steps := e
    have p : Program (k.during q n) [dispatch (k.during q n)] (k.during q (n+1)) := by
      rw [←k.one]
      exact .step (k.running q l) (.done _)
    have r := (ih (by omega)).join p
    rw [sample,List.range_succ,List.map_append,List.map_singleton,Part.equivalent l q]
    exact r

theorem sameSteps (k : Part) : k.tiny.steps=k.steps := by
  cases k with
  | finish => rfl
  | debit a n b => cases n <;> rfl
  | credit r h => cases r <;> rfl

theorem Order.program {k : Part} {rs : List Part} (h : Order k rs) (q : Bool) :
    Program (k.start q) (labels rs q) (final (flow (clean rs) q)) := by
  induction h generalizing q with
  | stop =>
    have p := during .finish q 2 (Nat.le_refl _)
    cases q <;> exact p
  | @next k j r e h ih =>
    have p := during k q k.steps (Nat.le_refl _)
    rw [Part.complete,Part.next,e] at p
    have t : k.tiny.out q=k.out q := by rw [←Part.change,tinyBlock,k.change]
    rw [labels,sameSteps,t]
    change Program _ _ (final (flow (k.tiny.block++clean r) q))
    rw [joined,tinyBlock,k.change];exact p.join (ih _)

end Rule30.Two.Feedback.Five.Watch.Fold.Blocks
