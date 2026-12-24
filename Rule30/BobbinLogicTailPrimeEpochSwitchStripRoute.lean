import Rule30.BobbinLogicTailPrimeEpochSwitchStripRecur

/-! The repeated 10 instruction has three physical continuations.
One advances into 110, one advances into another ready 00, and
the third clears at least two pairs in a single tick. -/
namespace Rule30.WriteChain.Strip

variable {w : Word}

theorem Pair.passage (h : Pair w false false) :
    let z := pad (skip (tick w)-1) (tick (tick w))
    atBit z 0=atBit w 4 ∧ atBit z 1=Next w := by
  have e : pad (skip (tick w)) (tick (tick w))=raw true (tick w) := join _
  have r := h.xx
  rw [show skip (tick w)=skip (tick w)-1+1 by omega] at e
  have eq (i : Nat) :
      atBit (pad (skip (tick w)-1) (tick (tick w))) i=
        atBit (raw true (raw true w)) (i+2) := by
    rw [←holds h.1.still,←e]
    rfl
  simp only [eq,Next,atRaw,atBit,h.1.1,h.1.2,h.2.1,h.2.2]
  cases atBit w 4 <;> cases atBit w 5 <;> decide

theorem Pair.enter (h : Pair w false false) (e : atBit w 4=false)
    (f : atBit w 5=false) : skip (tick w)=1 ∧ Ready (tick (tick w)) := by
  have p := h.passage
  dsimp only at p
  rw [Next,e,f] at p
  have q := h.xx
  have l : skip (tick w)-1=0 := by
    cases k : skip (tick w)-1 with
    | zero => rfl
    | succ n => rw [k] at p;exact Bool.noConfusion p.2
  rw [l] at p
  exact ⟨by omega,p⟩

theorem Pair.clear (h : Pair w false false) (e : atBit w 4=false)
    (f : atBit w 5=true) : 2≤skip (tick w) := by
  have p := h.passage
  dsimp only at p
  rw [Next,e,f] at p
  have m : normal (tick (tick w)) := clean _
  apply Classical.byContradiction
  intro l
  rw [show skip (tick w)-1=0 by omega] at p
  exact m.miss.elim (fun a => a p.1) (fun a => a p.2)

def selector (w : Word) := atBit w 4 || !(atBit w 5 || atBit w 6)

theorem Pair.written (h : Pair w true false) :
    atBit (tick (tick w)) 4=selector w ∧
    (selector w=false → atBit (tick (tick w)) 5=(!atBit w 5)) := by
  have l : Test w=true := by rw [Test,h.2.1];rfl
  rw [holds (h.1.retry l),holds h.1.still]
  simp only [selector,atRaw,atBit,h.1.1,h.1.2,h.2.1,h.2.2]
  cases atBit w 4 <;> cases atBit w 5 <;> cases atBit w 6 <;> cases atBit w 7 <;> decide

inductive Port where
  | high
  | ready
  | clear
deriving DecidableEq, Repr

def route (w : Word) := if selector w then Port.high else
  if atBit w 5 then Port.ready else Port.clear

def Exit (w : Word) : Port → Prop
  | .high => skip (evolve w 3)=1 ∧ High (evolve w 4)
  | .ready => skip (evolve w 3)=1 ∧ Ready (evolve w 4)
  | .clear => 2≤skip (evolve w 3)

theorem Pair.routed (h : Pair w true false) : Exit w (route w) := by
  obtain ⟨p,q⟩ := h.written
  rw [route]
  cases u : selector w with
  | true => exact h.yx.leave (p.trans u)
  | false =>
    specialize q u
    cases v : atBit w 5 <;> rw [v] at q
    · exact h.yx.clear (p.trans u) q
    · exact h.yx.enter (p.trans u) q

theorem Pair.different (w : Word) (p q : Port) (a : Exit w p) (b : Exit w q) :
    p=q := by
  cases p <;> cases q <;> first | rfl | skip
  · exact False.elim (Bool.noConfusion (a.2.1.symm.trans b.2.1))
  · have e := a.1
    change 2≤skip (evolve w 3) at b
    omega
  · exact False.elim (Bool.noConfusion (a.2.1.symm.trans b.2.1))
  · have e := a.1
    change 2≤skip (evolve w 3) at b
    omega
  · have e := b.1
    change 2≤skip (evolve w 3) at a
    omega
  · have e := b.1
    change 2≤skip (evolve w 3) at a
    omega

end Rule30.WriteChain.Strip
