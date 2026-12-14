import Rule30.Quad.CommandStream

/-!
A run of keep and invert operations transports an issued result
to another implication. This works with arbitrary data throughout.
-/
namespace Rule30.Quad.Command.Stream
open Motion (Tape)
open Fresh (assign)

def flag (b : Bool) : List Op → Bool
  | [] => b
  | o::s => flag (apply o b false) s

def Pure (s : List Op) := ∀ o∈s, o=.keep ∨ o=.invert
def Carries (s : List Op) := Pure s ∧ ∀ b, flag b s=b

instance (s : List Op) : Decidable (Carries s) := by
  unfold Carries Pure
  infer_instance

theorem straight (n : Nat) : Carries (List.replicate n .keep) := by
  constructor
  · exact fun _ e => Or.inl (List.mem_replicate.mp e).2
  intro b
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,flag];exact ih

variable {x : Row} {p : Bool} {v : Tape} {s : List Op}

theorem carry (w : Pure s) (h : Input x (wire s v) p) :
    Input (run x (s.length*272)) v (flag p s) := by
  induction s generalizing x p with
  | nil => exact h
  | cons o s ih =>
    rw [wire] at h
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm,run_add,flag]
    have l : Pure s := fun a e => w a (List.mem_cons_of_mem o e)
    apply ih l
    have z := h.round
    rcases w o (by simp) with rfl|rfl <;> exact z

theorem held (w : Carries s) (h : Input x (wire s v) p) :
    Input (run x (s.length*272)) v p := by
  have z := carry w.1 h
  rw [w.2] at z
  exact z

def interval (s : List Op) := 264+s.length*272

theorem deliver (w : Carries s) (h : Read x (wire s v)) (d : Bool) :
    Input (run (assign x 1 d) (interval s)) v d := by
  rw [interval,run_add]
  exact held w (h.sent d)

theorem reused (w : Carries s) (h : Read x (wire s (controller .imply v))) (d : Bool) :
    let y := run (assign x 1 d) (interval s)
    y 6=(!d) ∧ ∀ b, run (assign y 7 b) 8 1=(!d || b) :=
  ⟨(deliver w h d).data,fun b => ((deliver w h d).set b).1⟩

end Rule30.Quad.Command.Stream
