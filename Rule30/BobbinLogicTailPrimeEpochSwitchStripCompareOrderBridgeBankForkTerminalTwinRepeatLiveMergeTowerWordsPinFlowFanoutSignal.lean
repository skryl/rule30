import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowFanoutUniform

/-! On every visit all chosen receivers read one common
old bit and simultaneously output the isolated input bit
up to one common polarity. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Fanout
open Carrier (ray)
open Rule30.WriteChain.Bank.Degree (Word)

variable {w : Bool → Row} {h pin : Int} {s k t r m a : Nat} {f : Nat → Int}

theorem triples (p : Uniform (w false) (w true) h pin k r m a t f)
    (n i : Nat) (l : i<a) (b : Bool) :
    let u := t+stride k r m*n
    ray (w b) u (f i)=ray (w b) t (f 0) ∧
    ray (w b) (u+1) (f i)=ray (w b) (t+1) (f 0) := by
  intro u
  have e (d : Nat) (q : d≤2) :
      ray (w b) u (f i-↑d)=ray (w b) t (f 0-↑d) := by
    cases b
    · exact (p.same n i l d q).1
    exact (p.same n i l d q).2
  have z := e 0 (by decide)
  simp only [Int.natCast_zero,Int.sub_zero] at z
  refine ⟨z,?_⟩
  rw [Carrier.advance,Carrier.advance,z]
  have a := e 2 (by decide)
  have g := e 1 (by decide)
  simp at a g
  rw [a,g]

def copiesBit (w : Bool → Row) (h pin : Int) (r a : Nat) :=
  ∃t p : Nat,0<p ∧ ∃f : Nat → Int,∃old polarity : Bool,
    (∀i : Nat,i<a → h+↑r≤f i) ∧
    (∀i j : Nat,i<j → j<a → f i+4≤f j) ∧
    ∀n i : Nat,i<a →
      let u := t+p*n
      Decision (w false) (w true) pin u (f i) ∧
      ∀b : Bool,ray (w b) u (f i)=old ∧ ray (w b) (u+1) (f i)=(polarity ^^ b)

theorem transmit (p : Coupled (w false) (w true) h s k)
    (q : ∀i : Int,i≠pin → w false i=w true i) (r a : Nat) :
    copiesBit w h pin r a := by
  obtain ⟨t,_,_,f,c⟩ := copies p q r (a+1)
  let m := depth k r (a+1)
  have z := (c.loop 0).1
  simp only [Nat.mul_zero,Nat.add_zero] at z
  let old := ray (w false) t (f 0)
  let pol := ray (w false) (t+1) (f 0)
  have b := (z.writes 0 (by omega)).current
  refine ⟨t,stride k r m,c.gap,f,old,pol,fun i l => (z.limits i (by omega)).1,
    fun i j u v => z.disjoint i j u (by omega),?_⟩
  intro n i l u
  refine ⟨(c.loop n).1.writes i (by omega),?_⟩
  intro v
  have g := triples c n i (by omega) v
  rw [g.1,g.2]
  cases v
  · exact ⟨rfl,(Bool.xor_false _).symm⟩
  exact ⟨b.1.symm,(show ∀a b : Bool,a≠b → b=(a ^^ true) by decide) _ _ b.2⟩

theorem controller (o : Bool) (y : Row) (r a : Nat) :
    copiesBit (drive o y) 58287 (↑(upper o)-1) r a :=
  transmit (gate o y) (input o y) r a

theorem register {m n : Nat} (w : Word) (l : n<m) (r a : Nat) :
    copiesBit (change m w n) (slot n) (slot n) r a :=
  transmit (memory w l) (isolated w m n) r a

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Fanout
