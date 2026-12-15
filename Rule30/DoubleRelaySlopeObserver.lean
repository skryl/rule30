import Rule30.DoubleRelaySlopePrefix

/-!
A five-cell frame read gives the number and identities of the
ordinary instructions. Mode zero suppresses a pair of DECY
instructions or a single INCY on the affected full groups.
-/
namespace Rule30.Two.Feedback.Five.Watch.Fold.Slope
open Wire (At Tape flow site)
open Blocks (Order clean)
open Frame (Role)
open Fixed (Bits)

def labels : List Part → Bool → List Item
  | [],_ => []
  | k::ks,q => emit k q++labels ks (k.out q)

def group (r : Role) (q : Bool) : List Item :=
  match r.token with
  | .use k => emit k q
  | _ => []

def say (x : Row) (s : Int) :=
  if Pair.special x s then taskReports (Pair.task (Frame.read x s)) (x s)
  else group (Frame.read x s) (x s)

set_option maxRecDepth 2500 in
inductive Observed : Row → Int → Nat → List Item → Prop where
  | done {x s} (h : Pair.stop x s) : Observed x s 1 (say x s)
  | step {x s n rs} (h : ¬Pair.stop x s)
      (next : Observed (run x 143) (s-99) n rs) :
      Observed x s (n+1) (say x s++rs)

variable {m n l : Nat} {x : Row} {s : Int} {rs vs : List Item} {q : Bool}
variable {r : Role} {p : List Role} {u : Pair.Task} {ds : Tape}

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

theorem follow {k : Part} {ks : List Part} (h : Order k ks) (q : Bool) :
    Run (start k q) (labels ks q) (finish (flow (clean ks) q)) := by
  induction h generalizing q with
  | stop =>
    cases q
    · exact terminal false
    exact terminal true
  | @next k j ks e _ ih =>
    have a : k.tiny.out q=k.out q := by rw [←Part.change,Blocks.tinyBlock,k.change]
    change Run _ _ (finish (flow (k.tiny.block++clean ks) q))
    rw [labels,joined,Part.change,a]
    exact (motion e q).join (ih _)

theorem active (h : At m x (u.record++ds) q) :
    let j := site m (u.record++ds).length
    ¬Pair.stop x j ∧ say x j=taskReports u q := by
  have d := h.bit
  refine ⟨(Pair.active h).1,?_⟩
  rw [Pair.Task.record,List.append_assoc] at h
  have a := Pair.identify h
  rw [say,Pair.Task.record,List.append_assoc]
  rw [Pair.Task.record,List.append_assoc] at d
  rw [a.2,a.1,d,Pair.retraction,if_pos rfl]

theorem passive (h : At m x (Frame.deck (r::p)) q) :
    let j := site m (Frame.deck (r::p)).length
    (Pair.stop x j ↔ r=.judge) ∧ say x j=group r q := by
  have d := h.bit
  rw [Frame.expansion,←Pair.ordinary] at h d ⊢
  have a := Pair.identify h
  dsimp only [Pair.stop,say]
  rw [a.2,a.1,d]
  simp

theorem utter (r : Role) (p : List Role) (q : Bool) :
    labels (Frame.parts (r::p)) q=
      group r q++labels (Frame.parts p) (flow (clean r.token.role) q) := by
  rw [Frame.card,group]
  cases r.token with
  | idleY | idleX | hear _ => rfl
  | use k => simp [Blocks.Token.role,clean,labels,k.change]

theorem trace (e : Role.judge ∉ p) (h : At m x (Frame.deck (p++[Role.judge])) q) :
    Observed x (site m (Frame.deck (p++[Role.judge])).length) (p++[Role.judge]).length
      (labels (Frame.parts (p++[Role.judge])) q) := by
  induction p generalizing x q with
  | nil =>
    have a := passive (r:=.judge) (p:=[]) h
    rw [List.nil_append,utter]
    change Observed _ _ _ (_++[])
    rw [List.append_nil,←a.2]
    exact .done (a.1.mpr rfl)
  | cons r p ih =>
    simp only [List.mem_cons,not_or] at e
    rw [List.cons_append] at h ⊢
    have a := passive h
    have d := ih e.2 (Frame.next h)
    rw [←Frame.drift m r] at d
    rw [List.length_cons,utter,←a.2]
    exact .step (fun b => e.1 (a.1.mp b).symm) d

theorem traceSuffix {bs : Bits} (h : At m x (Frame.deck (Frame.suffix bs)) q) :
    Observed x (site m (Frame.deck (Frame.suffix bs)).length) (Frame.suffix bs).length
      (labels (Frame.parts (Frame.suffix bs)) q) := by
  have no (ts : Bits) (j : Nat) : Role.judge ∉ Frame.credit ts j := by
    induction ts generalizing j with
    | nil => simp [Frame.credit]
    | cons b ts ih => rw [Frame.credit];split <;> simp [ih]
  rw [Frame.suffix,Frame.plan,←List.append_assoc] at h ⊢
  exact trace (by simp [no,Frame.noStop]) h

end Rule30.Two.Feedback.Five.Watch.Fold.Slope
