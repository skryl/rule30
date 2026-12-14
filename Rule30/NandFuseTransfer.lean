import Rule30.NandFuseLogic

/-!
Stage proof. The actual selector is written by a NOR at tick 37.
Changing it changes the updates and the outgoing NAND, with every
future instruction in place. Changing either nonlinear gate's three
inputs preserves the rest of the program and that NAND.
-/
namespace Rule30.NandFuse
open Packet Stride Cert
open Forward (put)
open Forward.Cert (edited)
open NandPair (nand)

variable {s : Row} {j : Int} {x : Bool} {w : Program}

private theorem packet_window (h : Ready s j x w) :
    Has s (j-996) 1000 (block (w 1) (w 0) x) := by
  have near : Has s (j-498) 498 (packet (w 0)) := h.tape 0
  have far : Has s (j-996) 498 (packet (w 1)) := h.tape 1
  have e : Has s j 4 (Forward.state x) := h.reg
  have m := near.append (m:=4) (b:=Forward.state x)
    (by rw [show j-498+↑(498:Nat)=j by omega];exact e)
  exact far.append (m:=502) (b:=Plan.Packed.join 1 498 (packet (w 0)) (Forward.state x))
    (by rw [show j-996+↑(498:Nat)=j-498 by omega];exact m)

theorem read (h : Ready s j x w) : s j = x := by
  have e := h.reg 0 (by decide)
  change (Forward.state x).testBit 0 = s (j+↑(0:Nat)) at e
  cases x <;> simpa [Forward.state] using e.symm

theorem source (h : Ready s j x w) :
    NorSweep.Gate (run s 36) (j-18) (!x) false ∧ run s 37 (j-18) = x := by
  have g := start (w 1) (w 0) x
  have a := sound (packet_window h) g.1
  rw [(times x false false).1,show j-996+↑(36:Nat)=j-960 by omega] at a
  have k := g.2.1
  unfold NorPacket.triple at k
  rw [a _ (by decide),a _ (by decide),a _ (by decide),
    show j-960+↑(941:Nat)=j-18-1 by omega,show j-960+↑(941+1:Nat)=j-18 by omega,
    show j-960+↑(941+2:Nat)=j-18+1 by omega] at k
  have c : NorSweep.Gate (run s 36) (j-18) (!x) false := ⟨k.1,k.2.1,k.2.2⟩
  have e := c.result
  rw [Pulse.cell,show j-18-1+↑(1:Nat)=j-18 by omega,← run_add] at e
  exact ⟨c,by simpa [NorSweep.nor] using e⟩

def at37 (s : Row) (j : Int) (b : Bool) := put (run s 37) (j-18) b

theorem unchanged (h : Ready s j x w) : at37 s j x = run s 37 := by
  funext i
  rw [at37,put]
  split
  · rename_i e;rw [e,(source h).2]
  rfl

private theorem strip (h : Ready s j x w) (b : Bool) :
    Has (at37 s j b) (j-959) (k37 x) (t37 (w 1) (w 0) x b) := by
  have a := sound (packet_window h) (start _ _ _).2.2
  rw [(times x false b).2.1,show j-996+↑(37:Nat)=j-959 by omega] at a
  have z := edited a 941 b
  rw [show j-959+↑(941:Nat)=j-18 by omega] at z
  exact z

theorem preload (h : Ready s j x w) (b : Bool) :
    let r := at37 s j b
    run r 229 (j-127) = (w 0).1 ∧
    run r 230 (j-126) = !(w 0).1 ∧ run r 230 (j-122) = b := by
  have g := old (w 1) (w 0) x b
  have a := sound (strip h b) g.1
  rw [(times x (w 0).2 b).2.2.1,show j-959+↑(229:Nat)=j-730 by omega] at a
  have c := a.after (m:=608) 1 (by decide)
  rw [← run_add,show j-730+↑(1:Nat)=j-729 by omega] at c
  have z := g.2
  rw [a _ (by decide),c _ (by decide),c _ (by decide),
    show j-730+↑(603:Nat)=j-127 by omega,show j-729+↑(603:Nat)=j-126 by omega,
    show j-729+↑(607:Nat)=j-122 by omega] at z
  exact z

theorem window (h : Ready s j x w) (b : Bool) :
    Has (run (at37 s j b) 240) (j-116) 11 (context b (w 0).2 (w 0).1) := by
  have g := current (w 1) (w 0) x b
  have a := sound (strip h b) g.1
  rw [(times x (w 0).2 b).2.2.2.1,show j-959+↑(240:Nat)=j-719 by omega] at a
  have l : Has (run (at37 s j b) 240) (j-116) 11 ((t277 (w 1) (w 0) x b) >>> 603) := by
    intro i hi
    rw [Nat.testBit_shiftRight,a _ (by omega)]
    congr 1;omega
  exact l.replace (Nat.le_refl _) g.2

theorem advance (h : Ready s j x w) :
    Ready (run s 324) (j-174) (nand x (w 0).2) (fun i => w (i+1)) := by
  have e := h.next valid
  rw [show j+↑reader.ticks-↑reader.width=j-174 by change j+(324:Int)-498=j-174;omega] at e
  exact e

theorem complete (h : Ready s j x w) (b : Bool) :
    Ready (run (at37 s j b) 287) (j-174) (nand b (w 0).2) (fun i => w (i+1)) := by
  have out := sound (strip h b) (finish _ _ _ _)
  rw [(times x (w 0).2 b).2.2.2.2,show j-959+↑(287:Nat)=j-672 by omega] at out
  have both := Has.split (n:=498) (m:=4) (a:=packet (w 1))
    (b:=Forward.state (nand b (w 0).2)) out
  rw [show j-672+↑(498:Nat)=j-174 by omega] at both
  refine ⟨both.2,?_⟩
  intro k
  cases k with
  | zero =>
    rw [show reader.start (j-174) 0 = j-672 by change j-174-(498:Int)*(0+1)=j-672;omega]
    exact both.1
  | succ k =>
    intro i hi
    rw [(advance h).tape (k+1) i hi,show (324:Nat)=37+287 by decide,run_add]
    apply light_cone
    intro m _ upper
    change i < 498 at hi
    change m ≤ j-174-(498:Int)*(↑(k+1:Nat)+1)+↑i+↑(287:Nat) at upper
    exact (if_neg (by omega : m ≠ j-18)).symm

/-- Independent replacement of both triples on their actual rows.
Their light cones miss the next register and the unread program. -/
def changes (s : Row) (j : Int) (b : Bool) (v u : Three) :=
  let a := plant (run (at37 s j b) 240) (j-116) v
  plant (run a 2) (j-114) u

theorem resume (h : Ready s j x w) (b : Bool) (v u : Three) :
    Ready (run (changes s j b v u) 45) (j-174) (nand b (w 0).2) (fun i => w (i+1)) := by
  have eq (k : Int) (le : k ≤ j-171) :
      run (changes s j b v u) 45 k = run (at37 s j b) 287 k := by
    rw [show (287:Nat)=240+2+45 by decide,run_add,run_add]
    apply light_cone
    intro i _ hi
    rw [changes,untouched _ _ _ _ (by omega) (by omega) (by omega)]
    apply light_cone
    intro n _ hn
    exact untouched _ _ _ _ (by omega) (by omega) (by omega)
  have q := complete h b
  constructor
  · intro k hk
    change k < 4 at hk
    rw [eq _ (by omega)]
    exact q.reg k hk
  intro l k hk
  change k < 498 at hk
  rw [eq _ (by change j-174-(498:Int)*(↑l+1)+↑k ≤ j-171;omega)]
  exact q.tape _ _ hk

end Rule30.NandFuse
