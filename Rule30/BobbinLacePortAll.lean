import Rule30.BobbinLacePortWalk

namespace Rule30.ForwardLoom.Bobbin.Fifo.Lace.Port
open HiddenTile.Ivy.Fifo (Word line)
open Watched (alarm)
open Watched.Control Watched.Control.Motion
open Duet (Map first second compute select)
open Duet.Sync (ticks pad machine)
open Twelve.Guard (deadline)
set_option maxRecDepth 5200
set_option maxHeartbeats 1300000
set_option Elab.async false

/-! Uniform projection through three complete passes on all inputs.
The final, zero-only fourth pass is needed only on matching inputs. -/
open HiddenTile.Ivy.Fifo (table tick takeOne)
variable (u : Pairs) (z : Nat)

theorem always (k : Nat) (h : k<stamp (start u) 3) : front u k (q u z k) := by
  have e := leadLength u
  rw [stream,List.length_append] at e
  have a : stamp (start u) 3=secondEnd u+(printed (code u)).length := by
    rw [turnTime,measure,tally];omega
  by_cases f : k<(start u).length
  · simpa only [Nat.zero_add] using firstTurn u z k f
  by_cases g : k<secondEnd u
  · have t := secondTurn u z (k-(start u).length) (by omega)
    rwa [Nat.add_sub_of_le (by omega)] at t
  have t := newTurn u z (k-secondEnd u) (by omega)
  rwa [Nat.add_sub_of_le (by omega)] at t

theorem drained (h : same u) : line source (start u) (stamp (start u) 3)=zeros u := by
  have combine (n m : Nat) :
      List.replicate (n+m) false=List.replicate n false++List.replicate m false := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.succ_add,List.replicate_succ,List.replicate_succ,ih];rfl
  rw [rawThird]
  induction u with
  | nil => rfl
  | cons x u ih =>
    obtain ⟨a,b⟩ := x
    rw [same,List.map_cons,List.map_cons,List.cons.injEq] at h
    obtain ⟨e,g⟩ := h
    change a=b at e
    subst b
    rw [List.flatMap_cons,children,List.flatMap_append,←children,←children,ih g,zeros,
      zeros,increment,combine]
    cases a <;> rfl

theorem through (h : same u) (k : Nat) (a : k<last u) : front u k (q u z k) := by
  by_cases b : k<stamp (start u) 3
  · exact always u z k b
  have d : (stream u++printed (code u)).length=stamp (start u) 3 := by
    rw [List.length_append,leadLength,measure,turnTime,tally];omega
  have l : k-stamp (start u) 3<(zeros u).length := by
    rw [zeros,List.length_replicate,turnTime]
    rw [turnTime] at b
    unfold last secondEnd at *
    omega
  have t := portion u z _ [] _ _ (drained u h) d (by rw [List.append_nil]) _ l
  rwa [Nat.add_sub_of_le (by omega)] at t

theorem actual (k : Nat) (v : front u k (q u z k)) :
    ∃ w,line source (start u) k=q u z k::w ∧
    line source (start u) (k+1)=w++(if q u z k then table source k else []) := by
  obtain ⟨w,h⟩ := v
  refine ⟨w,h,?_⟩
  rw [tick,h]
  cases q u z k <;> simp [takeOne]

theorem correct (k : Nat) (g : ¬same u → k<stamp (start u) 3)
    (h : line source (start u) k≠[]) : front u k (q u z k) := by
  by_cases e : same u
  · apply through u z e
    exact Nat.lt_of_not_le (fun l => h ((haltedAt u k).mpr ⟨e,l⟩))
  exact always u z k (g e)

end Rule30.ForwardLoom.Bobbin.Fifo.Lace.Port
