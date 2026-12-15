import Rule30.ForwardLoomRecallRail

/-! Each group occupies twenty ticks. The fifth temporal bit is
the only free command. Every odd tick is a compulsory high. -/
namespace Rule30.ForwardLoom.Recall
open Seam Watched Watched.Control

def frames : Word → Word
  | [] => []
  | b::w => (op 3++frame b)++frames w
def value (w : Word) := Store.feed (frames w) 106
def writer (w : Word) (p : Rail) := line (frames w) p 106

theorem frames_append (u v : Word) : frames (u++v)=frames u++frames v := by
  induction u <;> simp [frames, *,List.append_assoc]

theorem original (u v : Word) : script (u++v)=frames u++script v := by
  induction u with
  | nil => rfl
  | cons b u ih =>
    rw [List.cons_append,shape,restBits,ih,frames,List.append_assoc,List.append_assoc]

theorem size (u : Word) : (frames u).length=20*u.length := by
  induction u with
  | nil => rfl
  | cons b u ih =>
    rw [frames,List.length_append,ih,List.length_cons]
    have d : (op 3++frame b).length=20 := rfl
    omega

theorem even (u : Word) : Rhythm (frames u) := by
  induction u with
  | nil => exact .ender
  | cons b u ih =>
    exact .pair _ (.pair _ (.pair _ (.pair _ (.pair _ (.pair _ (.pair _ (.pair _ (.pair _ (.pair _ ih)))))))))

theorem beat {w : Word} (e : Rhythm w) {x : Nat} (h : Clean w x) (p : Rail)
    (j : Nat) (l : 2*j+1<w.length) : run (line w p x) (2*j+1) 0=true := by
  induction e generalizing x j with
  | ender => simp at l
  | @pair w b e ih =>
    cases j with
    | zero => rw [show 2*0+1=1 by decide,low h];rfl
    | succ j =>
      simp only [List.length_cons] at l
      rw [show 2*(j+1)+1=1+(1+(2*j+1)) by omega,run_add,low h,run_add,low h.2]
      exact ih h.2.2 _ (by omega)

variable {u : Word} {q : Bool} {n : Nat} (a : Prefix u q n)
include a

theorem valid : Clean (frames u) 106 := by
  obtain ⟨x,_,k⟩ := a.station
  have g := k []
  rw [seed,machine,original,wired,←size] at g
  exact clean g

theorem wrote (p : Rail) :
    Gap (writer u p) (20*u.length) (build p (value u)) ∧
    Probe.Blank (writer u p) (20*u.length) := by
  rw [←size]
  refine ⟨(valid a).done p,?_⟩
  intro j l g
  rw [size] at l
  exact Bool.false_ne_true ((adjacent g).symm.trans
    (beat (even u) (valid a) p _ (by rw [size];omega)))

end Rule30.ForwardLoom.Recall
