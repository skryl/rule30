import Rule30.PentaSpliceGlintCert
import Rule30.PentaSpliceChimeRepeat

/-! The walker follows the raw orbit, even when a wire change
reroutes it. It is checked at every physical tick. -/
namespace Rule30.Penta.Splice.Glint
open Center.Reverse (word)
set_option Elab.async false
variable {z : Tape} {m : Nat → Row} {c : Nat → Bool} {i t : Nat}

def Guided (m : Nat → Row) (z : Tape) (c : Nat → Bool) :=
  ∀i t,t<65 →
    (route z i (c i)).Correct ((z.code i).1 && c i)
      (fun j => m (65*i+t) (j-27*↑i)) t

def wire (z : Tape) (d : Bool) (i : Nat) := (z.code i).2 || z.stateAt d i

theorem normal (z : Tape) (d : Bool) : Guided (run (z.begin d)) z (wire z d) := by
  intro i t l
  have h := block (z.runAt d i) l
  rw [show run (walk (z.begin d) i) t=fun j => run (z.begin d) (65*i+t) (j-27*↑i)
    from funext (position _ _ _)] at h
  exact h

theorem edited (z : Tape) (d : Bool) (k : Nat) (a : Bool) :
    Guided (Chime.Edit.film z d k a) z (fun i => (Chime.Edit.seen z d k a i).2) := by
  intro i t l
  let r := (Chime.Edit.seen z d k a i).2
  change (route z i r).Correct _ (Chime.Edit.frame z d k a i t) t
  by_cases g : i=k
  · subst i
    simp only [r,Chime.Edit.seen,if_pos rfl]
    by_cases small : t<13
    · rw [Chime.Edit.fresh (by omega) small]
      exact pre (z.runAt d k) a small
    rw [show t=13+(t-13) by omega,Chime.Edit.reset]
    exact post (z.runAt d k) a (t:=t-13) (by omega)
  rw [Chime.Edit.free g (by omega)]
  simp only [r,Chime.Edit.seen,if_neg g]
  exact block (Chime.Edit.active z d k a i) l

def seat (z : Tape) (i : Nat) (a : Bool) (t : Nat) :=
  (route z i a).seat t-27*↑i

theorem Guided.localView (h : Guided m z c) (i : Nat) (l : t<65) :
    let v := word (m (65*i+t)) (seat z i (c i) t) 5
    walker.stride v=(path (z.code i).1 (c i) (z.code (i+1)).2).testBit t ∧
    walker.flag v=(((z.code i).1 && c i) && (t==26)) := by
  have e := h i t l
  simp only [Plan.Correct,Chime.translated] at e
  exact e

private theorem sweep (h : Guided m z c) (u : walker.pointer m (65*i)= -5-27*↑i)
    (l : t≤65) : walker.pointer m (65*i+t)=seat z i (c i) t := by
  induction t with
  | zero => exact u
  | succ t ih =>
    rw [←Nat.add_assoc,Device.pointer,ih (by omega)]
    simp only [(h.localView i l).1]
    unfold seat Plan.seat
    rw [Plan.steps]
    rw [show (route z i (c i)).path=path (z.code i).1 (c i) (z.code (i+1)).2 by rfl]
    omega

theorem Guided.position (h : Guided m z c) (i : Nat) (l : t≤65) :
    walker.pointer m (65*i+t)=seat z i (c i) t := by
  apply sweep h _ l
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Nat.mul_succ,sweep h ih (by decide : 65≤65),seat,Plan.seat,route,full]
    simp only [plan,walker]
    omega

theorem Guided.report (h : Guided m z c) (i : Nat) (l : t<65) :
    walker.alarm m (65*i+t)=(((z.code i).1 && c i) && (t==26)) := by
  rw [Device.alarm,h.position i (Nat.le_of_lt l)]
  exact (h.localView i l).2

theorem Guided.signal (h : Guided m z c) (t : Nat) :
    walker.alarm m t=true ↔ ∃i,t=65*i+26 ∧ (z.code i).1=true ∧ c i=true := by
  constructor
  · intro u
    have g := h.report (t/65) (t:=t%65) (by omega)
    rw [Nat.div_add_mod,u,eq_comm,Bool.and_eq_true,Bool.and_eq_true,beq_iff_eq] at g
    exact ⟨t/65,by omega,g.1⟩
  rintro ⟨i,rfl,a,b⟩
  rw [h.report i (by decide),a,b];rfl

end Rule30.Penta.Splice.Glint
