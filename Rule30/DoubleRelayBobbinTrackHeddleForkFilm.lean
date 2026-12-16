import Rule30.DoubleRelayBobbinTrackHeddleForkPhase
import Rule30.DoubleRelayBobbinTrackHeddleForkInputs

/-! Two interventions affect only the indicated sites on their
respective ticks. The retained column includes the complete prefix
and all four-tick tests overlapping either edited row. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Heddle.Fork
open Center.Reverse (word short)
open Ripple (Guard Launch visit fired First)
open Packet
set_option Elab.async false
set_option maxHeartbeats 950000
set_option maxRecDepth 5000

/-- n counts complete turns before the turn containing the two pins. -/
def film (x : Row) (n : Nat) (a b : Bool) (t : Nat) : Row :=
  if t<11*n+8 then run x t else
  if t=11*n+8 then cut (visit x n) a else
  run (cut' (visit x n) a b) (t-(11*n+9))

def track (x : Row) (n : Nat) (a b : Bool) (t : Nat) :=
  film x n a b t 2

variable {x : Row} {n : Nat} {a b : Bool}

theorem ticks (x : Row) (n : Nat) (a b : Bool) :
    film x n a b (11*n+8)=Settle.put (run x (11*n+8)) 31 a ∧
    film x n a b (11*n+9)=Settle.put (Rule30.step (film x n a b (11*n+8))) 22 b := by
  have p : film x n a b (11*n+8)=cut (visit x n) a := by
    rw [film,if_neg (by omega),if_pos rfl]
  rw [p,film,if_neg (by omega),if_neg (by omega),Nat.sub_self,cut',cut,visit,run_add x (11*n) 8]
  exact ⟨rfl,rfl⟩

theorem beforeTurn (x : Row) (n : Nat) (a b : Bool) (t : Nat) (l : t<11*(n+1)) :
    track x n a b t=sample x t := by
  rw [track,film]
  by_cases k : t<11*n+8
  · rw [if_pos k];rfl
  rw [if_neg k]
  rcases (show t=11*n+8 ∨ t=11*n+9 ∨ t=11*n+10 by omega) with rfl|rfl|rfl
  · rw [if_pos rfl,sample,run_add];rfl
  · rw [if_neg (by omega),Nat.sub_self,sample,run_add];rfl
  rw [if_neg (by omega),show 11*n+10-(11*n+9)=1 by omega,sample,run_add]
  rfl

theorem afterTurn (x : Row) (n : Nat) (a b : Bool) (i : Nat) :
    track x n a b (11*(n+1)+i)=sample (steer (visit x n) a b) i := by
  rw [track,film,if_neg (by omega),if_neg (by omega),
    show 11*(n+1)+i-(11*n+9)=2+i by omega,sample,steer,←run_add]

private theorem same (h : Guard (visit x (n+1))) (g : Guard (steer (visit x n) a b))
    (t : Nat) (l : t<11*(n+1)+3) : track x n a b t=sample x t := by
  by_cases p : t<11*(n+1)
  · exact beforeTurn x n a b t p
  let i := t-11*(n+1)
  have d : i<22 := by dsimp [i];omega
  have r := h.quiet i d
  rw [sample,visit,←run_add] at r
  rw [show t=11*(n+1)+i by dsimp [i];omega,afterTurn]
  exact (g.quiet _ d).trans r.symm

private theorem initialLow (q : Guard x) (i : Nat) (l : i<11) :
    ¬ Hold.hit (sample x) i := by
  have p : ∀k : Fin 11,¬ Hold.hit (Hold.out false) k.val := by
    unfold Hold.hit;decide +kernel
  rw [Hold.hit,q.quiet _ (by omega),q.quiet _ (by omega),
    q.quiet _ (by omega),q.quiet _ (by omega)]
  exact p ⟨i,l⟩

theorem history (q : Guard x) (h : Guard (visit x (n+1)))
    (g : Guard (steer (visit x n) a b)) (t : Nat) :
    Hold.hit (track x n a b) t ↔ 11*(n+1)≤t ∧
      Hold.hit (sample (steer (visit x n) a b)) (t-11*(n+1)) := by
  by_cases l : t<11*(n+1)
  · rw [Hold.hit,same h g _ (by omega),same h g _ (by omega),
      same h g _ (by omega),same h g _ (by omega)]
    have u : Guard (visit x (t/11)) := q.through (fun i r => prior q h i (by omega))
    have p := initialLow u (t%11) (by omega)
    have e (j : Nat) : sample (visit x (t/11)) (t%11+j)=sample x (t+j) := by
      rw [sample,visit,←run_add,show 11*(t/11)+(t%11+j)=t+j by omega]
      rfl
    rw [Hold.hit,e 1,e 2,e 3,show sample (visit x (t/11)) (t%11)=sample x t from e 0] at p
    exact iff_of_false p (by omega)
  let s := t-11*(n+1)
  have p : Hold.hit (track x n a b) t ↔ Hold.hit (sample (steer (visit x n) a b)) s := by
    rw [show t=11*(n+1)+s by dsimp [s];omega,Hold.hit,afterTurn,
      Nat.add_assoc,afterTurn,Nat.add_assoc,afterTurn,Nat.add_assoc,afterTurn]
    rfl
  rw [p,and_iff_right (by omega : 11*(n+1)≤t)]

end Rule30.DoubleRelay.Bobbin.Track.Heddle.Fork
