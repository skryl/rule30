import Rule30.BobbinLogicReturnCyclerScan

/-! Regeneration of the testing location itself. Every 36-high
location reads a residue, increments it, and writes an exact copy of
itself, with an additional copy on residue one. Every group of five
therefore becomes six. The phase word is still supplied externally
to this *segment* theorem. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Bud
open Action (act below rep)
open Drift (Sends)
set_option Elab.async false
set_option maxRecDepth 10000

def trail (m : Fin 6) := route .plain ++ [0] ++ Rebase.history m
def path (m : Fin 6) (i : Digit) := i :: trail m

def output (i : Digit) := if i=1 then 1 else 0

theorem one (m : Fin 6) (i : Digit) :
    Sends (path m i) Rebase.unit (path m (i+1)) (rep (Rebase.image m) (output i)) := by
  have h := (up .plain i 1).join (sample_plain (i+1))
  rw [List.nil_append] at h
  have e : i+1=2 ↔ i=1 := (by decide +kernel : ∀ i : Digit, i+1=2 ↔ i=1) i
  by_cases a : i=1
  · rw [if_pos (e.mpr a)] at h
    rw [output,if_pos a,show rep (Rebase.image m) 1=Rebase.image m by simp [rep]]
    exact h.thenRun (Rebase.grow m)
  · rw [if_neg (fun f => a (e.mp f))] at h
    rw [output,if_neg a,rep]
    exact h.thenRun (Sends.empty _)

def after : Nat → Digit → Digit
  | 0,i => i
  | n+1,i => after n (i+1)

def births : Nat → Digit → Nat
  | 0,_ => 0
  | n+1,i => output i + births n (i+1)

theorem many (m : Fin 6) (n : Nat) (i : Digit) :
    Sends (path m i) (rep Rebase.unit n) (path m (after n i))
      (rep (Rebase.image m) (births n i)) := by
  induction n generalizing i with
  | zero => exact Sends.empty _
  | succ n ih =>
    rw [rep,births,Action.rep.add,after]
    exact (one m i).join (ih _)

theorem normalized {u v w p : Tape} {i : Digit} {s : Tape}
    (e : send i u=send i v) (g : Sends (i::s) v p w) : Sends (i::s) u p w := by
  unfold Sends at *
  rwa [act,below,e]

theorem single (m d : Fin 6) (i : Digit) :
    Sends (path m i) (Rebase.image d) (path m (after (Rebase.scalar d) i))
      (rep (Rebase.image m) (births (Rebase.scalar d) i)) :=
  normalized (Rebase.normalized d i) (many m _ _)

def unit := Rebase.image 5

theorem length : unit.length=36 := rfl

theorem double (i : Digit) :
    Sends (path 5 i) unit (path 5 (i+1)) (if i=1 then unit++unit else unit) := by
  have e : after (Rebase.scalar 5) i=i+1 := by decide +revert +kernel
  have b : births (Rebase.scalar 5) i=if i=1 then 2 else 1 := by decide +revert +kernel
  have g := single 5 5 i
  rw [e,b] at g
  split <;> rename_i h
  · rw [if_pos h] at g; exact g
  · rw [if_neg h] at g; exact g

theorem quintet (m : Fin 6) (i : Digit) :
    Sends (path m i) (rep Rebase.unit 5) (path m i) (Rebase.image m) := by
  have e : after 5 i=i := by decide +revert +kernel
  have b : births 5 i=1 := by decide +revert +kernel
  have g := many m 5 i
  rw [e,b,show rep (Rebase.image m) 1=Rebase.image m by simp [rep]] at g
  exact g

theorem change (m d : Fin 6) (i : Digit) (n : Nat) :
    Sends (path m i) (rep (Rebase.image d) (5*n)) (path m i)
      (rep (Rebase.image m) (Rebase.scalar d*n)) := by
  have h := Rebase.many d (5*n) i
  rw [←Nat.mul_assoc,Nat.mul_comm _ 5,Nat.mul_assoc,Action.rep.mul Rebase.unit] at h
  exact normalized h (Scale.copies (quintet m i) _)

theorem six (i : Digit) (n : Nat) :
    Sends (path 5 i) (rep unit (5*n)) (path 5 i) (rep unit (6*n)) :=
  change 5 5 i n

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Bud
