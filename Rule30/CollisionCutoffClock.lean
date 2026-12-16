import Rule30.CollisionDot
import Rule30.HiddenTileRestartInverse

/-! A quiet pair at the last guard word stays on its twelve-tick
cycle even as the weighted pulse arrives. We need a lower bound on
its travel time at every ordinary tick, including between guards. -/
namespace Rule30.Collision.Cutoff
open Packet Plan.Packed Ruler Weighted
open Chain (Pair)
open Address (blank)
open HiddenTile (Strip)
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

def guards (m : Nat) := List.replicate m blank
def clock (t : Nat) := evolve (Chain.block blank) (t%12)
def atEnd (j : Int) (m : Nat) := j-156*↑m

variable {x : Row} {j : Int} {m : Nat}

theorem quiet (m : Nat) : Chain.quietTape (guards m) := by
  intro p h
  rw [(List.mem_replicate.mp h).2]
  rfl

theorem endTile (h : Chain.Tape x j (guards m)) (l : 0<m) :
    Has x (atEnd j m) 156 (Chain.block blank) := by
  induction m generalizing j with
  | zero => omega
  | succ m ih =>
    rw [guards,List.replicate_succ,Chain.Tape] at h
    cases m with
    | zero => exact h.1
    | succ m =>
      rw [show atEnd j (m+1+1)=atEnd (j-156) (m+1) by unfold atEnd;omega]
      exact ih h.2 (by omega)

theorem cold (h : Chain.Tape x j (guards m)) (t : Nat) (l : 2*t+1<156*m) :
    Strip (frame x t) (atEnd j m) 2 (clock t) := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases small : t<12
    · intro k a
      have z := (endTile h (by omega)).after (m:=2) t (by omega) k a
      rw [clock,Nat.mod_eq_of_lt small,frame,show atEnd j m+↑k+↑t=atEnd j m+↑t+↑k by omega]
      exact z.symm
    intro k a
    have z := ih (t-12) (by omega) (by omega) k a
    have e : clock t=clock (t-12) := by unfold clock;rw [show t%12=(t-12)%12 by omega]
    rw [e,←z,show t=12+(t-12) by omega,Ruler.add]
    rw [show 12+(t-12)-12=t-12 by omega]
    unfold frame
    apply light_cone
    intro i _ r
    apply h.steady (quiet _)
    unfold atEnd at r
    omega

private def endWord := join 1 156 (Chain.block blank) 0x8710
private def tailState := chunk 172 endWord 26

private theorem terminalClock (r : Fin 19) :
    agree 2 (evolve tailState.2 r.val) (clock (78+r.val))=true := by decide +revert +kernel

theorem lastPair (h : Chain.Tape x j (guards 1)) (go : alarm x j)
    (t : Nat) (a : 78≤t) (b : t≤96) :
    Strip (frame x t) (atEnd j 1) 2 (clock t) := by
  have u : Has x (atEnd j 1) 172 endWord := (endTile h (by decide)).append
    (m:=16) (b:=0x8710) (by rw [show atEnd j 1+↑(156:Nat)=j by unfold atEnd;omega];exact go)
  have w : Has (run x 78) (atEnd j 1+↑(78:Nat)) 51 tailState.2 :=
    chunk_sound u 26 (by decide +kernel)
  let r : Fin 19 := ⟨t-78,by omega⟩
  have e : 78+r.val=t := by change 78+(t-78)=t;omega
  have y := (w.after (m:=2) r.val (by omega)).replace (Nat.le_refl _) (terminalClock r)
  rw [←run_add,e,show atEnd j 1+↑(78:Nat)+↑r.val=atEnd j 1+↑t by omega] at y
  intro k l
  rw [frame,show atEnd j 1+↑k+↑t=atEnd j 1+↑t+↑k by omega]
  exact (y _ l).symm

theorem passage (h : Chain.Tape x j (guards m)) (go : alarm x j)
    (t : Nat) (l : t≤96*m) (pos : 0<m) :
    Strip (frame x t) (atEnd j m) 2 (clock t) := by
  induction m generalizing x j t with
  | zero => omega
  | succ m ih =>
    by_cases a : t≤96
    · by_cases d : 2*t+1<156*(m+1)
      · exact cold h t d
      have z : m=0 := by omega
      subst m
      exact lastPair h go t (by omega) a
    rw [guards,List.replicate_succ] at h
    obtain ⟨b,c⟩ := Address.step h (by exact quiet (m+1)) go
    have z := ih b c (t-96) (by omega) (by omega)
    intro k r
    have e := z k r
    rw [frame,←run_add,show 96+(t-96)=t by omega,clock,
      show (t-96)%12=t%12 by omega,
      show atEnd (j-60) m+↑k+↑(t-96:Nat)=atEnd j (m+1)+↑k+↑t by unfold atEnd;omega] at e
    exact e

end Rule30.Collision.Cutoff
