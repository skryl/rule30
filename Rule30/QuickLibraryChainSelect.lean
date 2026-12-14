import Rule30.QuickLibraryChainSwitch

/-!
The first computed bit Q selects one of two schedules. The second
computed bit R is the command of the selected gate. One branch
gates the update of ray 9 by the command. The other uses ray 10
alone. All eight assignments of Q, R and the next operand occur.
-/
namespace Rule30.Quick.Seven.Library.Chain.Switch
open Braid

def tick (m : Nat) := 192+384*m

def q (m : Nat) := moving base (tick m+1) 16
def prior (m : Nat) := moving base (tick m+1) 14
def r (m : Nat) := moving base (tick m+2) 14
def cell (m t : Nat) := moving base (tick m+2+t) 10

theorem odd (m : Nat) : root.read base (2*m+1)=true := by
  have u := root.pair available m true
  rw [Stage.phase,root_zero] at u
  exact u

theorem launch (m : Nat) : root.load (2*m+1)=tick m := by
  change (2*m+1)*192+0=192+384*m
  omega

theorem write (m : Nat) : q m=(!moving base (tick m) 16) := by
  have e := ((root.linked available).writes (2*m+1)).1
  change moving base (root.fire base (2*m+1)+1) (root.output base)=
    (moving base (root.fire base (2*m+1)) (root.output base) ^^
      (root.rule base).issue (root.read base (2*m+1))) at e
  rw [Stage.fires,root_rule,launch,odd,show root.output base=16 from r1] at e
  simpa only [Plan.issue,Bool.xor_false,Bool.xor_true,Nat.add_zero] using e

theorem load (m : Nat) : relay.load m=tick m+1 := by
  change m*384+193=192+384*m+1
  omega

theorem read (m : Nat) : relay.read base m=q m := by
  rw [Stage.read,load,show relay.input base=16 from r1]
  rfl

theorem step (m : Nat) : r m=(prior m ^^ q m) := by
  have e := ((relay.linked available).writes m).1
  change moving base (relay.fire base m+1) (relay.output base)=
    (moving base (relay.fire base m) (relay.output base) ^^
      (relay.rule base).issue (relay.read base m)) at e
  rw [Stage.fires,relay_rule,load,read,show relay.output base=14 from r2] at e
  simpa only [Plan.issue,Bool.xor_false,Nat.add_zero] using e

theorem physical (m : Nat) : moving base (tick m+1) 15=false := by
  have e := (relay.linked available).line m
  change near base (relay.output base) (relay.fire base m)=
    (mask base (relay.output base) (relay.fire base m) && (relay.rule base).gate) at e
  rw [Stage.fires,relay_rule,load,show relay.output base=14 from r2] at e
  simpa only [near,Nat.add_zero,Bool.and_false] using e

theorem lifted (m : Nat) : (choose (q m)).load (m/2)=tick m+2 := by
  have e := relay.handoff available m
  rw [read,selected,Stage.fires,relay_rule,load] at e
  exact e

theorem command (m : Nat) : (choose (q m)).read base (m/2)=r m := by
  rw [Stage.read,lifted,show (choose (q m)).input base=14 from r2]
  rfl

def wait (v : Bool) := if v then 1 else 2

theorem when (m : Nat) :
    (choose (q m)).fire base (m/2)=tick m+2+wait (q m) := by
  rw [Stage.fires,chosen_rule,lifted]
  rfl

theorem route (m : Nat) :
    let t := tick m+2+wait (q m)
    let y := moving base t
    moving base (t+1) 10=(y 10 ^^ (!r m)) ∧
      moving base (t+1) 9=(y 9 ^^ (y 10 || ((!r m) && q m))) ∧
      moving base (t+2) 8=(y 8 ^^ ((!r m) && (y 9 == y 10))) := by
  have e := ((choose (q m)).linked available).writes (m/2)
  have clock := when m
  have addr := command m
  unfold Stage.fire at clock
  unfold Stage.read Stage.load at addr
  dsimp only at e
  rw [clock,addr,chosen_rule,show (choose (q m)).output base=10 from r3] at e
  simpa only [Plan.issue,Bool.xor_true] using e

theorem branch (u : Bool) (j : Nat) :
    q (2*j+u.toNat)=u := by
  have v := relay.pair available j u
  rw [Stage.phase,relay_zero,Bool.xor_false,read] at v
  exact v

theorem all (m : Nat) (u v w : Bool) :
    ∃ i<8, q (2*m+i)=u ∧ r (2*m+i)=v ∧ cell (2*m+i) (wait u)=w := by
  obtain ⟨j,lt,a,b⟩ := ((choose u).linked available).four m v w
  let z := 2*(m+j)+u.toNat
  have g : q z=u := branch _ _
  have l : z/2=m+j := by unfold z;cases u <;> simp <;> omega
  have h : 2*m+(2*j+u.toNat)=z := by unfold z;omega
  refine ⟨2*j+u.toNat,by cases u <;> simp <;> omega,?_⟩
  rw [h]
  refine ⟨g,?_,?_⟩
  · rw [←command,g,l]
    exact a
  change moving base (tick z+2+wait u) 10=w
  have e := when z
  rw [g,l] at e
  rw [←e,←show (choose u).output base=10 from r3]
  exact b

end Rule30.Quick.Seven.Library.Chain.Switch
