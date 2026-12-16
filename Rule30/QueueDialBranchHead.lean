import Rule30.QueueDialBranchSelect

/-! The first generated one is the first strobe on the actual loaded
queue. The logical bit uses opposite polarities at the two heads. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Branch
open Vote (Bits)
open Ruler (frame)
open Flare.Focus.Path (live)
open Watched.Control.Motion.Vault (Ray.walk)

def command (v : Bits) : Nat := if v.c then 8 else 9

variable (v : Bits)

theorem firstGenerated :
    (Tri.tape v).length≤command v ∧ (Tri.state v (command v)).tape.head?=some true ∧
    ∀j,(Tri.tape v).length≤j → j<command v → (Tri.state v j).tape.head?=some false := by
  have h : (Tri.tape v).length=8 := rfl
  have z : command v=8 ∨ command v=9 := by unfold command;split <;> simp
  refine ⟨by omega,?_,?_⟩
  · rcases v with ⟨a,b,c⟩
    cases a <;> cases b <;> cases c <;> decide +kernel
  intro j g l
  have u : j=8 := by omega
  have e : v.c=false := by cases a : v.c <;> simp [command,a] at l ⊢ <;> omega
  rw [u,(Tri.generated v).2.2]
  simp [Tri.output,e]

theorem here : live Tri.machine (Tri.tape v) (command v+1) := by
  intro i l g
  have z : command v=8 ∨ command v=9 := by unfold command;split <;> simp
  by_cases h : i<9
  · exact Tri.here v i h g
  have e : i=9 := by omega
  subst i
  change (Tri.state v 9).tape=[] at g
  have q : (Tri.state v 9).tape≠[] := by
    rcases v with ⟨a,b,c⟩
    cases a <;> cases b <;> cases c <;> decide +kernel
  exact q g

theorem dateLive :
    (Solo.clock v).P * Binary.elapsed Tri.machine (Tri.tape v) (command v)=date v := by
  rw [(Solo.fixed v).2]
  rcases v with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> decide +kernel

theorem gateAt8 :
    strobe ((Solo.clock v).row (Binary.elapsed Tri.machine (Tri.tape v) 8))=true ↔
    v.c=true := by
  rw [Fast.Clock.row,(Solo.fixed v).1,(Solo.fixed v).2,Tri.whenRead,select]
  rcases v with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem change10 : Ray.walk 0x35f38f6453b (112*2^10)=0x35f38f6453b ^^^ 1 :=
  Fast.Film.verify (w:=42) (n:=17) (by decide +kernel)

private theorem moved (i : Int) (h : 5≤i) :
    Solo.row v i=frame Common.core.x (Solo.phase v) (Tall.base+(i-5)) := by
  have p := Solo.rebase v 0 i h
  rwa [Ruler.origin,Nat.add_zero] at p

theorem tap10 : (Solo.clock v).tap 10=34 := by
  have j : Common.core.tap 10=Common.pin+16 := by
    apply Common.core.locate (Common.top.higher 16)
    rw [Common.period]
    exact change10
  have q := Ruler.front (Common.core.change 10) (Solo.phase v)
  rw [Fast.Clock.row,←Ruler.add,Common.period,Nat.add_comm,j] at q
  apply ((Solo.clock v).change 10).unique
  rw [Fast.Clock.row,(Solo.fixed v).1,(Solo.fixed v).2]
  constructor
  · rw [Solo.rebase _ _ _ (by decide),moved _ _ (by decide),
      show Tall.base+(34-5)=Common.pin+16 by unfold Tall.base;omega]
    exact q.1
  intro i h
  rw [Solo.rebase _ _ _ (by omega),moved _ _ (by omega)]
  exact q.2 _ (by unfold Tall.base;omega)

def triplet (c : Fast.Clock) (y : Row) := (y (c.tap 17),y (c.tap 14),y (c.tap 10))

theorem launch :
    let c := Solo.clock v
    let j := command v
    let n := Binary.elapsed Tri.machine (Tri.tape v) j
    let y := c.row n
    let s := Tri.state v j
    Binary.State c s n ∧ Binary.parse c 13 y j s.tape=true ∧
    s.tape.head?=some true ∧ c.P*n=date v ∧ strobe y=true ∧
    y (c.tap (j+1))=v.c ∧
    triplet c y=(!(if v.c then v.a else v.a ^^ v.b),v.b ^^ v.c,v.c) ∧
    (alarm y=true ↔ Halts CTS.next CTS.halted (Tri.start v)) := by
  have q := Solo.advance v _ (here v)
  dsimp only at q ⊢
  refine ⟨q.1,q.2.1,(firstGenerated v).2.1,dateLive v,?_⟩
  rw [Fast.Clock.row,(Solo.fixed v).1,dateLive]
  have h := (first v).1
  have r := raw v _ h
  refine ⟨h,?_,?_,?_⟩
  · unfold command
    split
    · rw [(Solo.taps v).1]
      exact r.2.2.2
    rw [tap10 v]
    exact r.2.2.1
  · rw [triplet,(Solo.taps v).2.2,(Solo.taps v).2.1,tap10 v,r.1,r.2.1,r.2.2.1]
  rw [alarm,h,Bool.true_and,selected _ _ h,Tri.verdict]

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Branch
