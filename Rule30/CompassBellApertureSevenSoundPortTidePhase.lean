import Rule30.CompassBellApertureSevenSoundPortTideQueue

/-!
Every selected launch has the same absolute Queue age modulo 13,
including startup. This phase rejects the old ten-bit counterfeit.
The phase comparison here is external.
-/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Port.Tide.Source
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Pulse (Word)
open Siren (Tape Cell)

private theorem combine {u v : Word} (a : Queue.body u%13=0) (b : Queue.body v%13=0) :
    Queue.body (u++v)%13=0 := by
  rw [Queue.append,Nat.add_mod,a,Nat.mul_mod,b]
  simp

theorem neutral (u : Tape) : Queue.body (render u)%13=0 := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    rw [render]
    refine combine ?_ ih
    cases a with
    | none => decide +kernel
    | some b => cases b <;> decide +kernel

private theorem zeroes (j : Nat) : Queue.body (List.replicate (60*j) false)%13=0 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Nat.mul_succ,←List.replicate_append_replicate]
    exact combine ih (by decide +kernel)

private theorem opening (m : Nat) :
    Queue.body (List.replicate (60*m+57) false++[true,false,true])%13=0 := by
  rw [←List.replicate_append_replicate,List.append_assoc]
  exact combine (zeroes m) (by decide +kernel)

theorem baseline (p : Plan.Target) : Queue.launch 0 (key p)%13=1 := by
  have a : build p=60*(p.prog.size-1)+57 := by
    have := p.prog.positive
    unfold build;omega
  rw [Queue.formula,Nat.pow_zero,Nat.one_mul,key,a,Nat.add_mod,opening]

theorem residue (i : Nat) : 2^(address i)%13=8 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [show address (i+1)=address i+180 by unfold address command;omega,
      Nat.pow_add,Nat.mul_mod,ih,show 2^180%13=1 by decide]

theorem locked (i : Nat) (v : Word) (z : Queue.body (false::v)%13=0) :
    Queue.launch (address i) v%13=4 := by
  rw [Queue.formula,Nat.mul_mod,residue,←Nat.mul_mod_mod]
  rw [Queue.body] at z
  simp [Bool.toNat] at z
  omega

theorem offPhase (i : Nat) : Queue.launch (address i) Chorus.short%13=0 := by
  rw [Queue.formula,Nat.mul_mod,residue]
  decide

variable (p : Plan.Target) (w : Word)

theorem balanced (i : Nat) (h : tape p w (command i)≠[]) :
    Queue.body (false::tape p w (command i))%13=0 := by
  by_cases z : i<p.prog.size
  · have g : command i<build p := by unfold command build;omega
    have a : build p-command i+1=60*(p.prog.size-i-1)+57 := by unfold command build;omega
    rw [tape,start,waiting p w _ (by omega),Seal.state]
    change Queue.body (false::(List.replicate (build p-command i) false++[true,false,true]))%13=0
    rw [←List.cons_append,←List.replicate_succ,a]
    exact opening _
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt z)
  obtain ⟨j,u,a⟩ := packets p w m
  rw [tape,selected,Siren.add,a] at h ⊢
  cases u with
  | nil =>
    rw [Siren.freeze (by rfl)] at h
    exact False.elim (h rfl)
  | cons b u =>
    cases b with
    | none =>
      rw [lit]
      exact neutral (none::u)
    | some b =>
      rw [quietOp]
      exact neutral (some b::u)

theorem phaseLock (i : Nat) (h : tape p w (command i)≠[]) :
    age p w (command i)%13=3 := by
  have g := (ready p w).ageAt h
  rw [(ready p w).starts] at g
  have b := locked i _ (balanced p w i h)
  rw [address,←g,Nat.add_mod,baseline] at b
  omega

theorem ticks {c : Clock} (g : Installed p w c) {i n : Nat}
    (h : Chorus.Ticket c (rules p w) (command i) n) :
    (c.P*n)%13=(c.P*3)%13 := by
  have t := (h.age g.loaded g.starts).2.2
  have a : n=age p w (command i) := (h.1.age g.loaded g.starts).2
  rw [a,Nat.mul_mod,phaseLock p w i t]
  exact (Nat.mul_mod c.P 3 13).symm

end Rule30.Watched.Control.Seven.Edge.Sound.Port.Tide.Source
