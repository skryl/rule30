import Rule30.BobbinLogicTailResonanceQuotientShrink
import Rule30.BobbinLogicTailResonanceQuotientRun

/-! One small source orbit really does revisit a normalized controller.
The third test input also shows why two samples cannot certify the
proposed affine rule. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Resonance.Quotient.Twice
open Action (rep)
open Drift (Sends)
open HiddenTile.Ivy.Fifo (line)
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

def controller : Tape := [3,3,3,0,3,3,0,3,3,3]
def cell : Tape := [3,3,3,0,3,3,3,3]
def input (n : Nat) := Energy.literal 0 (controller++rep cell n)
def state (n : Nat) := Rebase.Offset.row 0 controller cell n

theorem start (n : Nat) :
    turns (scan 0 (input n)) 1=state n := by
  rw [input,Energy.install];rfl

theorem normal (n : Nat) :
    state n=Rebase.Offset.latent 3 [3,0] 2 [1] n := by
  rw [state,Rebase.Offset.profile];rfl

theorem first : turns (state 8) 6=state 3 := by rw [normal,normal];decide +kernel
theorem second : turns (state 3) 6=state 0 := by rw [normal,normal];decide +kernel
theorem visits :
    let x := input 8
    read x (stamp x 1)=state 8 ∧
    read x (stamp x 7)=state 3 ∧
    read x (stamp x 13)=state 0 := by
  dsimp only
  simp only [Fifo.exact]
  rw [show 13=1+6+6 by rfl,show 7=1+6 by rfl,turns.add _ (1+6),turns.add _ 1 6,start,first,second]
  exact ⟨rfl,rfl,rfl⟩

def growing (n : Nat) := State.mk 4 (rep [1] n++[4])

theorem pulse (n : Nat) : turns (growing n) 3=growing (n+1) := by
  have keep : Sends [4,4,4] [1] [4,4,4] [1] := ⟨rfl,rfl⟩
  have add : Sends [4,4,4] [4] [4,4,4] [1,4] := ⟨rfl,rfl⟩
  have h := Sends.join (Fifo.Scale.copies keep n) add
  have k := Fifo.Scale.closes (p:=4) (q:=4) (i:=[4,4,4]) (a:=rep [1] n++[4])
    (by rw [h.1];rfl)
  rw [h.2] at k
  rw [growing,growing,rep.add,List.append_assoc]
  exact k

theorem grows (n : Nat) : turns (state 8) (13+3*n)=growing n := by
  induction n with
  | zero =>
    rw [show 13+3*0=6+6+1 by rfl,turns.add _ (6+6),turns.add _ 6 6,first,second]
    rfl
  | succ n ih => rw [Nat.mul_succ,←Nat.add_assoc,turns.add _ (13+3*n),ih,pulse]

theorem alive : ¬∃j,line source (input 8) j=[] := by
  rw [Fifo.halt,Depth.drop _ 1,start]
  rintro ⟨k,e⟩
  have stays (j : Nat) : (turns (state 8) (k+j)).ones=[] := by
    induction j with
    | zero => exact e
    | succ j ih => rw [Nat.add_succ,turns,turn,ih,send.nil]
  have h := stays (13+2*k)
  rw [show k+(13+2*k)=13+3*k by omega,grows] at h
  exact (show ([4] : Tape)≠[] by decide) (List.append_eq_nil_iff.mp h).2

theorem done : (turns (state 13) 19).ones=[] := by rw [normal];decide +kernel

theorem dies : ∃j,line source (input 13) j=[] := by
  rw [Fifo.halt,Depth.drop _ 1,start]
  exact ⟨19,done⟩

theorem misses (k : Nat) : turns (state 13) k≠state 6 := by
  by_cases h : k<19
  · have early : ∀t : Fin 19,turns (state 13) t.val≠state 6 := by
      simp only [normal]; decide +kernel
    exact early ⟨k,h⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h)
  have z : (turns (state 13) (19+j)).ones=[] := by
    clear h
    induction j with
    | zero => exact done
    | succ j ih => rw [Nat.add_succ,turns,turn,ih,send.nil]
  intro e
  rw [e] at z
  exact (show (state 6).ones≠[] by decide +kernel) z

theorem noBudget (budget : Nat) : ¬Shrink.Moves 0 controller cell 3 0 3 budget := by
  intro h
  obtain ⟨t,_,_,e⟩ := h 2
  exact misses t e

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Resonance.Quotient.Twice
