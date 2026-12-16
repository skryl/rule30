import Rule30.QueueVetoLastTaps

/-! The same two physical taps suffice after any common wait
on the actual and the reference orbit. The probes need not
measure the launch row at the command tick. -/
namespace Rule30.QueueVeto.Last
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Queue.Binary (age body)
open Queue.Flare.Focus.Path (state live plus successor)
open Pulse (Word)
open CTS (Program Config initial next halted)
set_option maxRecDepth 8192
open Ruler (frame)
open Queue.Binary (digit elapsed)

def compareAt (c : Clock) (j t s : Nat) :=
  pair c j (frame (c.row t) s)=pair c j (frame (reference c j) s)

variable {c : Clock} {j n m : Nat} {u : Word}

private theorem shift (h : ∀ i>c.tap (j+1), c.row n i=c.row m i) (s : Nat) :
    pair c j (frame (c.row n) s)=pair c j (frame (c.row m) s) ↔
      pair c j (c.row n)=pair c j (c.row m) := by
  have a : frame (c.row n) s (c.tap (j+1))=frame (c.row m) s (c.tap (j+1)) ↔
      c.row n (c.tap (j+1))=c.row m (c.tap (j+1)) := by
    constructor
    · exact fun e => Classical.byContradiction fun z => (Ruler.front ⟨z,h⟩ s).1 e
    intro e
    apply Ruler.same (a:=c.tap (j+1)) _ _ _ (Int.le_refl _)
    intro i l
    by_cases f : i=c.tap (j+1)
    · rwa [f]
    exact h _ (by omega)
  rw [pair,pair,pair,pair,Prod.mk.injEq,Prod.mk.injEq,a]
  by_cases q : c.row n (c.tap (j+1))=c.row m (c.tap (j+1))
  · have w : ∀i<j+2,c.row n (c.tap i)=c.row m (c.tap i) := by
      intro i l
      by_cases f : i=j+1
      · rwa [f]
      exact h _ (c.decreasing (by omega))
    have g := (c.band ..).mp ((c.residue ..).mpr (Queue.Binary.same_taps w))
    have f (i : Int) (l : i>c.tap (j+2)) : c.row n i=c.row m i := by
      by_cases r : i≤c.d
      · exact g _ l r
      rw [c.fixed _ _ (by omega),c.fixed _ _ (by omega)]
    constructor
    · exact fun e => ⟨q,Classical.byContradiction fun z => (Ruler.front ⟨z,f⟩ s).1 e.2⟩
    rintro ⟨_,e⟩
    refine ⟨q,Ruler.same (a:=c.tap (j+2)) ?_ _ _ (Int.le_refl _)⟩
    intro i l
    by_cases v : i=c.tap (j+2)
    · rwa [v]
    exact f _ (by omega)
  simp [q]

theorem delayed (a : c.E+n=age j u) (s : Nat) : compareAt c j n s ↔ mark u := by
  rw [compareAt,←inspect a,signal,reference]
  apply shift _ s
  have f : c.check (c.row n) (age j [true]) (j+1)=true :=
    (c.test ..).mpr (by rw [a,digit,digit])
  have g : c.check (reference c j) (age j [true]) (j+1)=true := by
    rw [reference,c.test,c.offset_age,
      show j+3=j+1+2 by omega,Nat.pow_add 2 (j+1),Nat.mul_assoc,Nat.add_mul_mod_self_left]
  intro i l
  by_cases r : i≤c.d
  · exact (((c.band ..).mp f) _ l r).trans (((c.band ..).mp g) _ l r).symm
  rw [c.fixed _ _ (by omega),c.fixed _ _ (by omega)]

end Rule30.QueueVeto.Last
