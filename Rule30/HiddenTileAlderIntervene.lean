import Rule30.HiddenTileAlderLate

/-! Combine independent interventions across as many stages as
desired. Each stage allows one writer or child veto and a separate
flip of the late operand. Two flips restore the original report. -/
namespace Rule30.HiddenTile.Alder

inductive Cut
  | keep | writer | child

structure Test where
  a : Bool
  b : Bool
  d : Bool
  cut : Cut
  late : Bool

def Test.job (e : Test) : Job := (e.a,e.b,e.d)
def Test.result (e : Test) : Job :=
  (e.a,match e.cut with | .keep => e.b | _ => false,e.d ^^ e.late)

def switch (v : Nat → Row) (t : Nat) :=
  if t<4849 then v t else run (Mast.flip (v 4849) (-2)) (t-4849)

def Test.begin (e : Test) (x : Row) : Nat → Row :=
  if e.b then match e.cut with
  | .keep => run x
  | .writer => change x (Mast.writing e.a) (Mast.site e.a)
  | .child => change x (Mast.reading e.a) 849
  else run x

def Test.orbit (e : Test) (x : Row) :=
  if e.late then switch (e.begin x) else e.begin x

def experiments : List Test → Row → Nat → Row
  | [],x,t => run x t
  | e::es,x,t => if t<period then e.orbit x t
                 else experiments es (e.orbit x period) (t-period)

variable {x y : Row} {b d : Bool} {v : Nat → Row} {e : Test}

theorem Trial.switched (r : Trial v y b d) : Trial (switch v) y b (!d) := by
  have u : switch v 4849=Mast.flip (v 4849) (-2) := rfl
  refine ⟨?_,by rw [u];exact r.2.1.swap,by rw [u];exact r.2.2.1.swap,?_⟩
  · intro t l
    rw [switch,if_pos l]
    exact r.1 _ l
  intro t
  rw [u,switch,if_neg (by omega),Nat.add_sub_cancel_left]

theorem Test.check (h : Ready x e.a e.b e.d y) :
    Trial (e.orbit x) y e.result.2.1 e.result.2.2 := by
  have z : Trial (e.begin x) y e.result.2.1 e.d := by
    cases e with
    | mk a b d cut late =>
      cases b <;> cases cut
      · exact h.trial
      · exact h.trial
      · exact h.trial
      · exact h.trial
      · exact h.checkedWriter
      exact h.checkedChild
  rw [Test.orbit,show e.result.2.2=(e.d ^^ e.late) by rfl]
  split
  · rename_i g
    rw [g,Bool.xor_true]
    exact z.switched
  rename_i g
  rw [Bool.eq_false_iff.mpr g,Bool.xor_false]
  exact z

theorem comparisons (es : List Test) (h : State (es.map Test.job) x) (t : Nat) :
    detector.fires (experiments es x t) ↔ timeline (es.map Test.result) t := by
  induction es generalizing x t with
  | nil => exact iff_of_false (h.blank _) id
  | cons e es ih =>
    rw [List.map_cons] at h
    have u : Ready x e.a e.b e.d (chain (es.map Test.job)) := h.ready
    have v := Test.check u
    rw [List.map_cons,experiments,timeline]
    split
    · exact v.report (warm _) t ‹_›
    exact ih v.next _

theorem combined (es : List Test) (t : Nat) :
    detector.fires (experiments es (board (es.map Test.job)) t) ↔
      timeline (es.map Test.result) t :=
  comparisons es (placed _) t

end Rule30.HiddenTile.Alder
