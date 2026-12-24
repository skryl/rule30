import Rule30.BobbinLogicTailPrimeEpochSwitchStripTrainRearm
import Rule30.BobbinLogicTailPrimeEpochSwitchStripTrainImpact

/-! The intermediate decision is the next accumulator bit. The next
packet uses that computed bit as an input and updates two other cells. -/
namespace Rule30.WriteChain.Strip.Head.Train.Rearm

variable {x : Row} {i : Int} {p : Panel}

private theorem physical {v : Word} (h : channel x i v) (t j : Nat) :
    Rule30.run x t (i+↑t+↑j)=(Packet.evolve (value v) t).testBit j := by
  have g : Packet.Has x i (j+1+2*t) (value v) :=
    fun k _ => (exactValue v k).trans (h k).symm
  exact (g.after (m:=j+1) t (Nat.le_refl _) j (by omega)).symm

theorem reload (h : channel x i p.word) :
    channel (Rule30.run x 256) (i+256) p.next.word := by
  intro j
  have a := physical h 256 j
  rw [later,exactValue] at a
  exact a

theorem cycle (h : channel x i p.word) (m : Nat) :
    channel (Rule30.run x (256*m)) (i+256*↑m) (p.series m).word := by
  induction m with
  | zero => simpa [Rule30.run,Panel.series] using h
  | succ m ih =>
    rw [Nat.mul_succ,run_add,show i+256*↑(m+1:Nat)=i+256*↑m+256 by omega,Panel.series]
    exact reload ih

private theorem observed (h : channel x i p.word) {j : Nat} (l : j<4) :
    Rule30.run x 8 (i+11+↑j)=atBit (label p) j := by
  have g := congrArg (fun a : Nat => a.testBit j) (arriving p)
  dsimp only at g
  rw [receiver,flight_eq,show 16=2^4 by decide,Nat.testBit_mod_two_pow,decide_eq_true l,
    Bool.true_and,Nat.testBit_shiftRight,exactValue] at g
  rw [show i+11+↑j=i+↑(8:Nat)+↑(3+j:Nat) by omega,physical h,g]

theorem collision (h : channel x i p.word) :
    meeting (Rule30.run x 8) (i+11) p.acc p.enable p.data := by
  have a := observed h (by decide : 0<4)
  rw [Int.natCast_zero,Int.add_zero] at a
  exact ⟨a,observed h (by decide : 1<4),observed h (by decide : 2<4),
    observed h (by decide : 3<4)⟩

theorem decision (h : channel x i p.word) :
    Rule30.run x 9 (i+12)=p.next.acc ∧ Rule30.run x 9 (i+13)=p.data := by
  rw [show i+12=i+11+1 by omega,show i+13=i+11+2 by omega]
  exact relay (collision h)

theorem carry (h : channel x i p.word) :
    let y := Rule30.run x 256
    let b := Rule30.run x 9 (i+12)
    y (i+259)=b ∧ Rule30.run y 256 (i+513)=(p.next.carry ^^ (b && p.fire)) := by
  have a := reload h
  have c := a 3
  have d := reload a 1
  rw [show i+256+↑(3:Nat)=i+259 by omega] at c
  rw [show i+256+256+↑(1:Nat)=i+513 by omega] at d
  dsimp only
  rw [(decision h).1]
  exact ⟨c,d⟩

theorem repeated (h : channel x i p.word) (m : Nat) :
    let y := Rule30.run x (256*m)
    let j := i+256*↑m
    let q := p.series m
    let b := Rule30.run y 9 (j+12)
    b=q.next.acc ∧ Rule30.run y 256 (j+259)=b ∧
      Rule30.run (Rule30.run y 256) 256 (j+513)=(q.next.carry ^^ (b && q.fire)) :=
  ⟨(decision (cycle h m)).1,carry (cycle h m)⟩

end Rule30.WriteChain.Strip.Head.Train.Rearm
