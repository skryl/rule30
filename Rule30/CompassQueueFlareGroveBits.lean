import Rule30.CompassQueueFlareGroveInstall

/-! A single raw bit at a given index is the only input to
that index of the Relay test. The length padding is inert. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Grove
open Pulse (Word)
open CTS (Program Config initial next halted)
open Focus.Path (state plus)
open Bell.Crest.Scan.Relay (tape Fault FaultAt Form FirstMark Clear scale size)
open Cut.Double (testAt deadline)

variable {d e i j k : Nat} {w v : Word}

private theorem padding (n i : Nat) :
    (List.replicate n true++[true])[i]?≠some false := by
  induction n generalizing i with
  | zero => cases i <;> simp
  | succ n ih =>
    cases i
    · simp [List.replicate_succ]
    simp only [List.replicate_succ,List.cons_append,List.getElem?_cons_succ]
    exact ih _

private theorem remaining (w : Word) (n i : Nat) :
    (w.map Bool.not++List.replicate n true++[true])[i]?=some false ↔
      w[i]?=some true := by
  induction w generalizing i with
  | nil => simp [padding]
  | cons b w ih =>
    cases i
    · simp
    exact ih _

theorem bit (d : Nat) (w : Word) (i : Nat) :
    Fault (head w) (fields d w++[true]) i ↔ w[i]?=some true := by
  cases i with
  | zero => cases w <;> simp [Fault,head]
  | succ i =>
    rw [Fault,fields,remaining]
    cases w <;> simp

theorem read (d : Nat) (w : Word) (i : Nat) :
    let z := Bell.Crest.Scan.Relay.data (pack d w) i
    (z.1 || !z.2)=true ↔ w[i]?=some true :=
  (Bell.Crest.Scan.Relay.copied _ _ _ i).trans (bit d w i)

theorem recover {d e : Nat} {w v : Word} (h : w.length=2^d) (g : v.length=2^e)
    (u : pack d w=pack e v) : d=e ∧ w=v := by
  have a := congrArg size u
  rw [scaleAt h,scaleAt g] at a
  obtain rfl := recoverDepth a
  refine ⟨rfl,List.ext_getElem (h.trans g.symm) ?_⟩
  intro i l r
  have f := read d w i
  rw [u] at f
  have b := f.symm.trans (read d v i)
  rw [List.getElem?_eq_getElem l,List.getElem?_eq_getElem r,Option.some.injEq,Option.some.injEq] at b
  exact (show ∀ a b : Bool, (a=true ↔ b=true) → a=b by decide) _ _ b

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Grove
