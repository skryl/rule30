import Rule30.CouplerStripeSelectBankVoteEastRulerProgramDriveReturnSpineSwitchMachineCycle
import Rule30.CouplerStripeSelectBankVoteEastRulerProgramDriveReturnSpineSwitchBurstBank

/-! Start with the evolving address machine and add a
finite number of independent deep controllers. Each marker
launch uses the current register values. Every 1024th launch
repeats the literal requests and enters a transfer chain. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return.Selector.Burst
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
open Switch.Register (right Shared Cycle)
attribute [local irreducible] cell Switch.Register.right


def board (d : Input) (us : List Literal) := load (root d) 141 us
def level (i : Nat) := 141+139*i

theorem ready (d : Input) : Ready (root d) 141 := by
  have q : Holds (root d).row false false d.a true false := trim (eastern d)
  have a := outside (valid d) q 134
  change pos (root d) 141< -33-↑(134:Nat) at a
  exact ⟨valid d,by change _< -39;omega⟩

theorem compiled (d : Input) (us : List Literal) :
    Bank (root d) (board d us) 141 us := compile (ready d) us

theorem unchanged (d : Input) (us : List Literal) :
    Suffix (board d us).row 0 (-35) (bits false false d.a true false ⟨d.g,d.z⟩) := by
  have h : pos (root d) 141+128< -39 := (ready d).gap
  intro i
  rw [start,(compiled d us).same _ (by omega),←start (root d).row,eastern]

variable {r : Spine.Frame} {k : Nat} {u : Literal}

theorem Installed.raw (a : Installed r k u) (j : Nat) (l : j≤9) :
    read r.row 0 (pos r k) j=u.val.testBit (9-j) := by
  rw [read,Switch.Register.start,show pos r k-↑j=pos r k-9+↑(9-j:Nat) by omega]
  exact a.input _ (by omega)

theorem Installed.word (a : Installed r k u) : word r.row 0 (pos r k)=u.val := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases l : i<10
  · rw [Burst.word,Plan.Packed.pack_bit,decide_eq_true l,Bool.true_and,Switch.Register.start]
    exact a.input i l
  rw [Burst.word,Plan.Packed.pack_bit,decide_eq_false l,Bool.false_and]
  exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le u.isLt
    (Nat.pow_le_pow_right (n:=2) (by decide) (show 10≤i by omega)))).symm

theorem Installed.requests (a : Installed r k u) (m : Nat) :
    let t := pulse 64 k*(1024*m)
    let o := pos r k
    let x := r.row
    pulseBit x t o=fire u.val ∧ commandBit x t o=again u.val ∧
    read x (t+2) o 3=(u.val.testBit 6 ^^ fire u.val) ∧
    read x (t+4) o 4=(u.val.testBit 5 ^^ fire u.val) ∧
    read x (t+8) o 6=(u.val.testBit 3 ^^ fire u.val) ∧
    read x (t+16) o 7=(u.val.testBit 2 ^^ fire u.val) ∧
    read x (t+32) o 9=(u.val.testBit 0 ^^ again u.val) := by
  have h := a.active.fires (1024*m)
  obtain ⟨c,d⟩ := a.active.on m
  obtain ⟨f,g⟩ := command r.row 0 (pos r k)
  rw [a.word] at f g
  have w := h.actual.trans (c.trans f.symm)
  have y := h.condition.trans (d.trans g.symm)
  refine ⟨w,y,?_,?_,?_,?_,?_⟩
  · rw [h.written.update,c,←f,a.active.repeat m 3 (by decide),a.raw _ (by decide)]
  · rw [h.copied.update,w,a.active.repeat m 4 (by decide),a.raw _ (by decide)]
  · rw [h.third.update,w,a.active.repeat m 6 (by decide),a.raw _ (by decide)]
  · rw [h.fourth.update,w,a.active.repeat m 7 (by decide),a.raw _ (by decide)]
  rw [h.fifth.update,y,a.active.repeat m 9 (by decide),a.raw _ (by decide)]

theorem program (g z u v w : Bool) (us : List Literal) :
    let r := board ⟨false,g,z,u,v,w⟩ us
    (∀m,Machine.Visit r.row m (Machine.state r.row m)) ∧
    (∀m,Machine.key r.row (m+2)=(!Machine.key r.row m)) ∧
    (∀i (l : i<us.length),Installed r (level i) us[i]) ∧
    ∀i,i<us.length → ∀m,
      let t := pulse 64 (level i)*m
      let o := pos r (level i)
      Run r.row t o ∧ Chain r.row 0 (o-9) (t+32) ∧
      Flow.output r.row 0 (o-9) (t+32) 0=(read r.row t o 9 ^^ commandBit r.row t o) := by
  let d : Input := ⟨false,g,z,u,v,w⟩
  have q : Suffix (board d us).row 0 (-35) (bits false false false true false ⟨g,z⟩) :=
    unchanged d us
  have c := compiled d us
  refine ⟨Machine.forever q,fun m => (Machine.phase q m).1,c.active,?_⟩
  intro i l m
  have f := (c.active i l).active
  have h := c.next.valid
  have b : pos (board d us) (141+139*i)< -14-↑(141+139*i:Nat) := h.deep _
  exact ⟨f.fires m,f.lane m 0 (by omega) h.high h.left⟩

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return.Selector.Burst
