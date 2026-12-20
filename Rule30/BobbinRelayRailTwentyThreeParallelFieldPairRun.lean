import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairPath

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
Each operation ends in a fresh pair after a common 56 ticks. The input to a program comes from two independent raw sites. The entire unread suffix survives at each step.
-/

namespace Field.Pair
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r : Nat} {b h : Bool} {p : Bits}

private theorem pass {a m u : Trace} {w : List Bool} {word l : Nat}
    (hn : 2≤n) (f : Mark x n a) (l₀ : 4≤a.length)
    (d : drop x n=Rec.concat word.testBit (l+2) (Repeat.unscan u (prefixTape w (reserve k s))))
    (e : examine l word [] a (u.reverse ++ m)=true)
    (g : Works m (label p) w k) :
    let y := steps x (u.length+12*k)
    let j := n+(l+2)+width w
    Mark y j (label p) ∧ drop y j=s := by
  obtain ⟨q,z⟩ := Stage.unpack d
  rw [past_irrelevant l₀ _ _ _ (trace x n 4)] at e
  obtain ⟨r,t⟩ := Live.split (examine_ok hn q rfl f.future e)
  have b : drop (steps x u.length) (n+(l+2))=prefixTape w (reserve k s) := by
    rw [Repeat.before,show trace _ _ _=u from r,z,Repeat.packed]
  obtain ⟨v,h⟩ := packet g (by omega) ⟨t⟩ b
  dsimp only
  rw [steps_add]
  exact ⟨h,by rw [Repeat.before,show trace _ _ _=stack k from v,Field.endStock b,
    reserve,Repeat.packed]⟩

theorem Gate.run (a : Gate) (hn : 2≤n) (f : Mark x n (label p)) (d : drop x n=a.load s) :
    Mark (steps x 56) (n+83) (label (a.update p)) ∧ drop (steps x 56) (n+83)=s := by
  have h : 4≤(label p).length := by
    obtain ⟨b,c⟩ := p
    cases b <;> cases c <;> decide
  have e := pass (l:=11) (s:=s) (word:=a.head) (u:=a.prior)
    hn f h d (a.check p) (a.path p)
  rw [show a.prior.length=8 by cases a <;> rfl] at e
  exact e

theorem boot (b : Bool) (hn : 2≤n) (f : Mark x n (register h)) (d : drop x n=bootLoad b s) :
    Mark (steps x 62) (n+92) (label (b,h)) ∧ drop (steps x 62) (n+92)=s :=
  pass (l:=6) (s:=s) (word:=bootHead b) (u:=bootPrior)
    hn f (by cases h <;> decide) d (bootCheck (b,h)) (bootPath (b,h))

def seed (p : Bits) (s : Tape) := Machine.Fixed.supply 0 p.2 (bootLoad p.1 s)

theorem start (p : Bits) (s : Tape) :
    Mark (steps (seed p s) 62) 108 (label p) ∧ drop (steps (seed p s) 62) 108=s := by
  obtain ⟨a,q⟩ := Machine.Fixed.start 0 p.2 (bootLoad p.1 s)
  have m : Mark (seed p s) 16 (register p.2) := a.mark
  exact boot p.1 (by decide) m q

theorem pins (p : Bits) (s : Tape) (j : Nat) :
    seed p s j=if j=9 then p.2 else if j=18 then p.1 else seed (false,false) s j := by
  have a : ∀d : Bool, ∀u : Fin 16,(Field.head d).testBit u.val=
      if u.val=9 then d else (Field.head false).testBit u.val := by decide +kernel
  have b : ∀d : Bool, ∀u : Fin 8,(bootHead d).testBit u.val=
      if u.val=2 then d else (bootHead false).testBit u.val := by decide +kernel
  unfold seed Machine.Fixed.supply
  by_cases l : j<16
  · rw [Rec.concat,Rec.concat,if_pos l,if_pos l,if_neg (by omega : j≠18)]
    exact a p.2 ⟨j,l⟩
  rw [Rec.concat,Rec.concat,if_neg l,if_neg l,if_neg (by omega : j≠9),
    Machine.Fixed.preload,Machine.Fixed.preload,bootLoad,bootLoad]
  by_cases u : j-16<8
  · rw [Rec.concat,Rec.concat,if_pos u,if_pos u]
    simp only [show j=18 ↔ j-16=2 by omega]
    exact b p.1 ⟨j-16,u⟩
  rw [Rec.concat,Rec.concat,if_neg u,if_neg u,if_neg (by omega : j≠18)]

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
