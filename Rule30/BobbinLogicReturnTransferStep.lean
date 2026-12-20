import Rule30.BobbinLogicReturnTransfer

/-! The positive instruction transfers one unit from the timer to
the live accumulator. All stored instructions advance uniformly.
The same 15-sweep law applies to every remaining count. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Transfer
open Action (act below rep)
open Drift (Sends Wait flat)
open Reel (ticks)
set_option Elab.async false

def trigger : Tape := [4,1,2,3,1,1,4,1,2,0,4,4,4,2,2,4,2,4,1,1,1,2]

def block (x : Nat) := ticks 1 (5*x)++[4]
def state (d : Tape) (x m : Nat) (s : State) : State := ⟨4,d++block x++pad m (store s)⟩

theorem still (x : Nat) : Wait 15 (ticks 1 x) (ticks 1 x) := by
  apply Reel.copies
  apply Reel.sound
  decide +kernel

theorem add (i : Digit) (g : i=0 ∨ i=2 ∨ i=4) (n : Nat) :
    Wait 15 (ticks 1 (5*n)++[i]) (ticks 1 (5*(n+1))++[i]) := by
  have h : Wait 15 [i] (ticks 1 5++[i]) := by
    apply Reel.sound
    rcases g with rfl|rfl|rfl <;> decide +kernel
  rw [Nat.mul_succ,Reel.ticks_add,List.append_assoc]
  exact (still _).join h

theorem save {w : Tape} (g : safe w) (m : Nat) :
    Wait 15 (pad m w) (pad (m+1) w) := by
  induction w with
  | nil => exact Sends.empty _
  | cons i w ih =>
    have h := g i (List.mem_cons_self ..)
    simp only [pad,List.flatMap_cons]
    exact (add i (h.imp_right Or.inl) m).join (ih (fun j l => g j (List.mem_cons_of_mem _ l)))

def ready (d : Tape) (y : Nat) := Wait (15*y) d trigger

theorem peel {d : Tape} {y : Nat} (g : ready d (y+1)) :
    ∃v,Wait 15 d v ∧ ready v y := by
  rw [ready,Wait,Sends,show 15*(y+1)=15+15*y by omega,Drift.flat.add,
    Action.extend,Action.below.append] at g
  obtain ⟨l,r⟩ := List.append_inj g.1 (Action.length _ _)
  exact ⟨_,⟨l,rfl⟩,r,g.2⟩

theorem advance {d v : Tape} (h : Wait 15 d v) (x m : Nat) (s : State) :
    turns (state d x m s) 15=state v (x+1) (m+1) s := by
  have g := (h.join (add 4 (by decide) x)).join (save (safe_banks (steer 3 s.write s.ones)) m)
  have l := Scale.closes (p:=4) (q:=4) (i:=flat 15) (a:=(state d x m s).ones)
    (by rw [show act (state d x m s).ones (flat 15)=flat 15 from g.1];rfl)
  rw [show below (state d x m s).ones (flat 15)=(state v (x+1) (m+1) s).ones from g.2] at l
  exact l

theorem step {d : Tape} {y : Nat} (h : ready d (y+1)) (x m : Nat) (s : State) :
    ∃v,ready v y ∧ turns (state d x m s) 15=state v (x+1) (m+1) s := by
  obtain ⟨v,a,b⟩ := peel h
  exact ⟨v,b,advance a x m s⟩

theorem transfer {d : Tape} {y : Nat} (h : ready d y) (x m : Nat) (s : State) :
    turns (state d x m s) (15*y)=state trigger (x+y) (m+y) s := by
  induction y generalizing d x m with
  | zero =>
    have e : d=trigger := h.2
    rw [e];rfl
  | succ y ih =>
    obtain ⟨v,b,a⟩ := step h x m s
    rw [show 15*(y+1)=15+15*y by omega,turns.add,a,ih b]
    rw [Nat.succ_add,Nat.succ_add];rfl

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Transfer
