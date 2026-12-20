import Rule30.BobbinRelayRead

/-!
For every input length, one ordered list of sites and times gives
all 2+3L NAND outputs of the five-rule computation. Every sample
matches one generated nonempty FIFO command. The detector itself
requires none of this schedule.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Finite
open HiddenTile.Holly.Home
open HiddenTile.Ivy.Fifo (Word line)
open Quad.Command.BobbinStation.Bank
open Array.Source (circuit)
open Fold.Source (stages)
set_option Elab.async false
set_option maxRecDepth 5500
set_option maxHeartbeats 950000

def points (k : Nat) : Nat → List Point
  | 0 => [verdict k]
  | n+1 => missed k::joined k::inverse k::points (k+1) n

def schedule (n : Nat) := begin::points 0 n
def before (a b : Point) := a.1<b.1
def high (w : Word) (p q : Bool) (i : Nat) :=
  Fifo.Exact.date Fifo.Exact.verdict (p::q::w) (circuit w.length) ((p::q::w).length+i)

variable {w : Word} {k n i j : Nat} {p q : Bool}

theorem count (n : Nat) : (schedule n).length=3*n+2 := by
  have z (k : Nat) : (points k n).length=3*n+1 := by
    induction n generalizing k with
    | zero => rfl
    | succ n ih => simp [points,ih];omega
  simp [schedule,z]

private theorem timing (k n : Nat) :
    (∀a∈points k n,clock (3*k+1)<a.1) ∧ (points k n).Pairwise before := by
  induction n generalizing k with
  | zero => simp [points,verdict]
  | succ n ih =>
    obtain ⟨r,h⟩ := ih (k+1)
    simp only [points,List.pairwise_cons,h,and_true,forall_eq_or_imp,List.mem_cons]
    unfold before missed joined inverse clock period
    unfold clock period at r
    repeat' apply And.intro
    all_goals first | omega | (intro a h;have := r a h;omega)

theorem sorted (n : Nat) : (schedule n).Pairwise before := by
  rw [schedule,List.pairwise_cons]
  refine ⟨fun a l => ?_,(timing 0 n).2⟩
  have z := (timing 0 n).1 a l
  unfold before begin
  unfold clock period at z
  omega

private theorem rest (v : Word) (p q : Bool) (l : k≤w.length) (h : w.drop k=v) :
    (points k v.length).map (sample (board w p q))=stages (total w (p && q) k) v := by
  induction v generalizing k with
  | nil => rw [List.length_nil,points,List.map_cons,decision l,stages];rfl
  | cons d v ih =>
    have u : k<w.length := by
      have a := congrArg List.length h
      rw [List.length_drop,List.length_cons] at a
      omega
    rw [List.drop_eq_getElem_cons u,List.cons.injEq] at h
    have z : letter w k=d := by rw [letter,List.getElem?_eq_getElem u,h.1];rfl
    rw [List.length_cons,points,List.map_cons,List.map_cons,List.map_cons,
      current u,merged u,negated u,ih (by omega) h.2,totalNext u,z,stages]

theorem allGates (w : Word) (p q : Bool) :
    (schedule w.length).map (sample (board w p q))=
      Fifo.Action.answers (p::q::w) (circuit w.length) := by
  rw [schedule,List.map_cons,first,rest w p q (Nat.zero_le _) (List.drop_zero),
    Fold.Source.complete,show total w (p && q) 0=(p && q) by simp [total]]
  rfl

theorem sourceAt (l : i<(schedule w.length).length) (p q : Bool) :
    (Fifo.Action.result (p::q::w) (circuit w.length))[(p::q::w).length+i]?=
      some (sample (board w p q) (schedule w.length)[i]) := by
  rw [Fifo.Action.result,←allGates,List.getElem?_append_right (by omega),
    Nat.add_sub_cancel_left,List.getElem?_map,List.getElem?_eq_getElem l];rfl

theorem generated (l : i<(schedule w.length).length) (p q : Bool) :
    let t := high w p q i
    let b := sample (board w p q) (schedule w.length)[i]
    Fifo.phase t=Fifo.Exact.phaseOf b ∧
      ∃ ys,line source (Array.Source.tape w p q) t=true::ys ∧
        line source (Array.Source.tape w p q) (t+1)=ys++Fifo.Exact.mark b := by
  obtain ⟨u,e⟩ := List.getElem?_eq_some_iff.mp (sourceAt l p q)
  dsimp only
  rw [←e]
  exact Fifo.Exact.generated _ _ _ _ u

theorem ordered (u : i<(schedule w.length).length) (l : j<(schedule w.length).length)
    (e : i<j) (p q : Bool) :
    high w p q i<high w p q j ∧ (schedule w.length)[i].1<(schedule w.length)[j].1 := by
  have h := (List.getElem?_eq_some_iff.mp (sourceAt l p q)).choose
  exact ⟨Fifo.Exact.increasing _ _ _ _ _ (by omega) h,
    List.pairwise_iff_getElem.mp (sorted w.length) _ _ u l e⟩

end Rule30.ForwardLoom.Bobbin.Relay.Finite
