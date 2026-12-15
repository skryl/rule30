import Rule30.TwoRenewPipelineStream

/-!
Feedback also works after one first-result edit. In every carry
mode the handoff retains the original unread operands and policies.
-/
namespace Rule30.Two.Renewal.Pipeline
open Binary (Mode Word initial last active advance debt)
open Feedback.Five Feedback Recurrent
open Control hiding Word

def edited (d : Bool) (u : Word) (a : Bool) (v : Word) (c : Bool) :=
  (!d)::revised u a (v++[false]) (initial c d)

def editMode (d : Bool) (u : Word) (a : Bool) (v : Word) (c : Bool) :=
  revisedExit u a (v++[false]) (initial c d)

variable {x y : Row} {d a c : Bool} {u v : Word}

theorem Active.focus (h : Active x y d (u++a::v) c) :
    Scan (frame x 4) y (u++a::(v++[false])) (initial c d) := by
  have p := h.scan
  rwa [List.append_assoc,List.cons_append] at p

theorem Active.changed (h : Active x y d (u++a::v) c) :
    (revisedView x u.length v.length).first=edited d u a v c ∧
    (revisedView x u.length v.length).Live y (editMode d u a v c) := by
  obtain ⟨_,b,_,e⟩ := unit h.start
  have t := h.focus.both
  rw [List.length_append,List.length_singleton,spill_first] at t
  have g := h.focus.packet
  rw [List.length_append,List.length_singleton] at g
  dsimp only [revisedView]
  refine ⟨by rw [edited,b,t.1],?_,?_,?_⟩
  · dsimp only [revisedView]
    rw [e,t.2,b,difference]
  · dsimp only [revisedView,editMode]
    exact g
  dsimp only [revisedView]
  rw [b,t.1]
  exact changed_borrow_eq c d a u (v++[false])

theorem Active.used (h : Active x y d (u++a::v) c) :
    let z := place (frame x 4) u.length
    flip z 2=(!run z 3 2) ∧ cut z 3=(!run z 4 3) := by
  exact ⟨by simp [flip,toggle],(actual h.focus.suffix.first).2.2⟩

theorem Ready.revised {f : Nat → Job} {i : Nat} (h : Ready f i x c)
    (p : (f i).arg.high=u++a::v) :
    let t := revisedView x u.length v.length
    t.Live (restTape f i) (editMode (f i).arg.low u a v c) ∧
    Ready f (i+1) (frame t.post 2) (follow (f i).policy t) := by
  have r := h.active
  rw [p] at r
  have g := r.changed.2
  exact ⟨g,View.Live.relay (k:=(f i).policy) g⟩

theorem no_debt (w : Word) {m : Mode} (e : m≠.dec) : last w m≠.dec := by
  induction w generalizing m with
  | nil => exact e
  | cons a w ih =>
    rw [last]
    exact ih (by cases m <;> cases a <;> simp_all [Binary.advance])

theorem keeps_debt (w : Word) (m : Mode) (d : Bool) :
    debt (last w (change d m))=debt (last w (advance d m)) := by
  unfold change
  split
  · rfl
  next p =>
    have a : ∀ b, advance b m≠.dec := by
      intro b
      cases m <;> cases b <;> simp_all [Binary.advance]
    rw [debt,debt,decide_eq_false (no_debt w (a _)),decide_eq_false (no_debt w (a _))]

theorem edit_underflow (d : Bool) (u : Word) (a : Bool) (v : Word) (c : Bool) :
    debt (editMode d u a v c)=debt (Binary.outcome d (u++a::v) c) := by
  rw [editMode,revisedExit,keeps_debt,Binary.outcome,←Binary.high_finish,
    List.append_assoc,List.cons_append,Binary.last_append u,last]

theorem Active.keeps (h : Active x y d (u++a::v) c) :
    (revisedView x u.length v.length).post 2=(watch x (u++a::v).length).post 2 := by
  rw [h.changed.2.underflow,h.read.2.2.underflow,edit_underflow]

end Rule30.Two.Renewal.Pipeline
