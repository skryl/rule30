import Rule30.BobbinLogicReturnCyclerRelayRates

/-! Decode each register with a single traversal of the ordered high
labels. The first field supplies the reference, so the observer does
not need to know the rate, selected branch or number of elapsed updates. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Relay.Choice.Rates
open Action (rep)
open Reel (ticks)
open HiddenTile.Ivy.Fifo (line)
set_option Elab.async false
set_option maxRecDepth 12000

def counts : Tape → Nat → List Nat
  | [],_ => []
  | d::t,x => if d=2 then x::counts t 0 else counts t (if d=1 then x+1 else x)

def values (w : Tape) :=
  match counts w 0 with
  | [] => []
  | t::v => v.map (· - t)

theorem run (n : Nat) (w : Tape) (x : Nat) :
    counts (ticks 1 n++w) x = counts w (x+n) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    change counts (1::(ticks 1 n++w)) x = _
    change counts (ticks 1 n++w) (x+1) = _
    rw [ih,show x+1+n=x+(n+1) by omega]

theorem tally (j r : Nat) (w : Tape) (x : Nat) :
    counts (block j r++w) x = (x+r*j+j)::counts w 0 := by
  induction r generalizing x with
  | zero =>
    change counts ((ticks 1 j ++ [2])++w) x = _
    rw [List.append_assoc,run,Nat.zero_mul,Nat.add_zero]
    rfl
  | succ r ih =>
    have h : block j (r+1)=mark j 0 ++ block j r := by
      rw [block,rep,List.append_assoc];rfl
    rw [h,mark,List.append_assoc,List.append_assoc,run]
    change counts (block j r++w) (x+j)=_
    rw [ih,Nat.succ_mul]
    congr 1
    omega

theorem lanes (v : List Register) (b : Bool) (j : Nat) :
    counts (cells j b v) 0 = v.map (fun a => a.value+a.rate b*j+j) := by
  induction v with
  | nil => rfl
  | cons a v ih => rw [cells,run,Nat.zero_add,tally,ih,List.map_cons]

theorem parse (v : List Register) (b : Bool) (j : Nat) :
    values (bank j b v) = v.map (fun a => a.value+a.rate b*j) := by
  rw [values,bank,tally,lanes,Nat.zero_mul,Nat.zero_add]
  simp [List.map_map,Function.comp_def]

variable {k n : Nat} {b : Bool}

theorem every (h : Hits k n b) (v : List Register) (j : Nat) :
    let w := seed k n v
    values (Fifo.read w (stamp w (6*k+42+3*j))).ones =
      v.map (fun a => a.value+a.rate b*j) := by
  dsimp only
  rw [orbit h]
  exact parse v b j

theorem permanent (h : Hits k n b) (v : List Register) :
    ¬∃t,line source (seed k n v) t=[] := by
  rw [Fifo.halt]
  rintro ⟨t,ht⟩
  have z := orbit h v t
  dsimp only at z
  rw [Fifo.exact] at z
  have e (d : Nat) :
      (turns (Fifo.scan 0 (seed k n v)) (t+d)).ones=[] := by
    induction d with
    | zero => exact ht
    | succ d ih =>
      rw [Nat.add_succ,turns,turn,ih]
      rfl
  have g := e (6*k+42+2*t)
  rw [show t+(6*k+42+2*t)=6*k+42+3*t by omega,z] at g
  have c := congrArg (fun w => counts w 0) g
  change counts (block t 0++cells t b v) 0=[] at c
  rw [tally] at c
  contradiction

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Relay.Choice.Rates
