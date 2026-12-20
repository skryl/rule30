import Rule30.BobbinLogicTailResonanceQuotientOrigin

/-! Expose the organically generated second passage to a data word.
One common word emits zero or three at the selected passage count,
and disappears on the other schedule. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Resonance.Quotient.Twice
open Drift (Sends convert)
open Mirror.Latch (writeDigit writeState)
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000

def clock (b : Bool) := if b then long++short else short
def data (b : Bool) := if b then large else small

def base : Bool → Bool → Tape
  | false,false => [2,1,1,1,1,0,0,3,3,3,3,0,0,0,3,1,1,1,0,0,0,4,1,2,2,2,2,0,1]
  | false,true => [1,0,0,0,1,1,1,0,0,0,0,2,0,1,4,1,2,2,1,1,1,1,0,1,2,2,1,1,1]
  | true,false => [3,0,0,3,0,1,1,0,0,3,3,2,2,3,0,1,1,2,1,0,1,1,3,2,2,3,0,3,1,3,3,1,1,1,1]
  | true,true => [3,3,0,1,1,0,0,0,3,1,1,3,4,4,3,3,3,1,1,1,1,0,0,0,3,3,1,1,1,3,1,1,1,4,1,1]

def packet (i d : Bool) := convert [4,1] [4,1] (base i d)

theorem raised {w v : Tape} (h : Sends [4,1] w [4,1] v) :
    Sends [4,2] w [4,2] (Suffix.rotate 1 v) := by
  simp only [Sends,Action.act,Action.below,List.cons.injEq] at h ⊢
  obtain ⟨⟨a,b,_⟩,c⟩ := h
  have r := Suffix.translate (send 4 w).ones 1 1
  rw [show (1:Digit)+1=2 by rfl,c] at r
  rw [Action.translate _ 1] at b
  rw [r,Action.translate _ 2]
  exact ⟨⟨a,(show ∀d : Digit,1+d=1→2+d=2 by decide) _ b,trivial⟩,rfl⟩

def residual (b : Bool) : Tape :=
  if b then [4,1,3,3,4,1,1,2,3,3] else [1,2,3,3]

theorem produced (i d b : Bool) :
    Sends (clock b) (packet i d) (clock b)
      (if i=b then [if d then 3 else 0] else []) := by
  have x := Drift.realizes [4,1] [4,1] (base i d) rfl
  have e : Sends (residual b) (if b then Suffix.rotate 1 (base i d) else base i d)
      (residual b) (if i=b then [if d then 3 else 0] else []) := by
    apply Reel.sound
    cases i <;> cases d <;> cases b <;> decide +kernel
  cases b
  · exact x.thenRun e
  · exact (raised x).thenRun e

def pairs (i : Bool) (v : Tape) := v.flatMap fun x => packet i (x==3)
def ready (v : Tape) := ∀x∈v,x=0 ∨ x=3

theorem formed {v : Tape} (i b : Bool) (h : ready v) :
    Sends (clock b) (pairs i v) (clock b) (if i=b then v else []) := by
  induction v with
  | nil => simpa [pairs] using Sends.empty (clock b)
  | cons x v ih =>
    have a := produced i (x==3) b
    have g := a.join (ih fun z e => h z (List.mem_cons_of_mem _ e))
    rw [pairs,List.flatMap_cons]
    rcases h x (by simp) with rfl|rfl <;> cases i <;> cases b <;> exact g

def select (f : Bool → Tape) := pairs false (f false)++pairs true (f true)

theorem choose (f : Bool → Tape) (h : ∀i,ready (f i)) (b : Bool) :
    Sends (clock b) (select f) (clock b) (f b) := by
  have y := (formed false b (h false)).join (formed true b (h true))
  cases b <;> simpa only [select,Bool.false_eq_true,Bool.true_eq_false,
    if_true,if_false,List.append_nil,List.nil_append] using y

theorem writable (s : State) : ready (writeState 3 s) := by
  intro x h
  rw [writeState,List.mem_append] at h
  rcases h with h|h
  · obtain ⟨d,_,p⟩ := List.mem_flatMap.mp h
    simp only [writeDigit,List.mem_append,List.mem_replicate,List.mem_singleton] at p
    rcases p with (⟨_,rfl⟩|rfl)|⟨_,rfl⟩ <;> simp
  · exact Or.inr (List.mem_replicate.mp h).2

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Resonance.Quotient.Twice
