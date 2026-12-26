import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightLogicSource

/-!
On the one launched orbit, pin three at each register boundary
is the previous result. Pin minus eight is the complement of the
new operand. Six turns later pin three is their conditional update.
The same answer is already visible after two turns.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Logic.Trio.Source
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 7200000

variable {n : Nat} (s : Source n) (q : Fin n)

def value (x : Bool) : Nat → Bool
  | 0 => x
  | k+1 => nor (value x k) (s.bit q k)

def reg (w k : Nat) := s.data q w (6*k+2)

theorem loaded (w k : Nat) : s.reg q w k=round (s.data q w (6*k)) := by
  rw [reg,show s.data q w (6*k+2)=transfer six (s.data q w (6*k+1)) from s.step q w k 1,
    show s.data q w (6*k+1)=transfer three (s.data q w (6*k)) from s.step q w k 0]
  rfl

theorem soon (w k : Nat) :
    s.data q w (6*k+4)=compute (head (s.bit q k)) (s.reg q w k) := by
  rw [show s.data q w (6*k+4)=transfer (issue (s.bit q k) 3) (s.data q w (6*k+3)) from
        s.step q w k 3,
      show s.data q w (6*k+3)=transfer (issue (s.bit q k) 2) (s.data q w (6*k+2)) from
        s.step q w k 2]
  cases s.bit q k <;> rfl

theorem nextReg (w k : Nat) :
    s.reg q w (k+1)=compute (block (s.bit q k)) (s.reg q w k) := by
  rw [loaded,Nat.mul_succ,
      show s.data q w (6*k+6)=transfer (issue (s.bit q k) 5) (s.data q w (6*k+5)) from
        s.step q w k 5,
      show s.data q w (6*k+5)=transfer three (s.data q w (6*k+4)) from s.step q w k 4,soon]
  cases s.bit q k <;> rfl

theorem stable (u v : Bool) (z k : Nat) :
    (state (s.value q (u && v) k)).Holds (s.reg q (input u v z) k) := by
  induction k with
  | zero =>
    rw [loaded]
    exact (initial u v z).2
  | succ k ih =>
    rw [nextReg,value]
    exact update ih _

theorem product (u v : Bool) (z : Nat) :
    let r := s.row q (input u v z)
    r 2=u ∧ r 4=v ∧ Rule30.run r 8 2=(u && v) ∧ Rule30.run r 16 1=(u && v) := by
  let w := input u v z
  have p : w.testBit 2=u := (projection u v z 2).trans (by simp)
  have a : w.testBit 4=v := (projection u v z 4).trans (by simp)
  have h : s.data q w 1=transfer three w := s.step q w 0 0
  have f := s.field q w 1 3
  rw [h] at f
  exact ⟨(s.field q w 0 2).trans p,(s.field q w 0 4).trans a,
    f.trans (initial u v z).1,(s.field q w 2 3).trans (visible (s.stable q u v z 0))⟩

theorem readout (u v : Bool) (z k : Nat) :
    s.pin q (input u v z) (6*k+2) 3=s.value q (u && v) k :=
  (s.field q _ _ 3).trans (visible (s.stable q u v z k))

theorem feedback (u v : Bool) (z k : Nat) :
    let w := input u v z
    let t := 6*k+2
    let prior := s.pin q w t 3
    let d := !(s.pin q w t (-8))
    s.pin q w (t+2) 3=nor prior d ∧ s.pin q w (t+6) 3=s.pin q w (t+2) 3 := by
  let w := input u v z
  have now := s.field q w (6*k+4) 3
  rw [soon,early (s.stable q u v z k)] at now
  have last := s.readout q u v z (k+1)
  rw [value,show 6*(k+1)+2=6*k+2+6 by omega] at last
  dsimp only
  rw [readout,operandPin,Bool.not_not]
  exact ⟨now,last.trans now.symm⟩

theorem direct (u v : Bool) (z k : Nat) :
    let r := s.row q (input u v z)
    let t := 48*k+16
    let p : Int := 1-6*↑k
    Rule30.run r (t+16) (p-2)=(!Rule30.run r t p && Rule30.run r t (p-11)) ∧
    Rule30.run r (t+48) (p-6)=Rule30.run r (t+16) (p-2) := by
  have a := s.feedback q u v z k
  dsimp only [pin,nor] at a
  dsimp only
  rw [show 48*k+16=8*(6*k+2) by omega,
    show 8*(6*k+2)+16=8*(6*k+2+2) by omega,
    show 8*(6*k+2)+48=8*(6*k+2+6) by omega,
    show (1:Int)-6*↑k-2=0-↑(6*k+2+2:Nat)+3 by omega,
    show (1:Int)-6*↑k-6=0-↑(6*k+2+6:Nat)+3 by omega,
    show (1:Int)-6*↑k-11=0-↑(6*k+2:Nat)+(-8) by omega,
    show (1:Int)-6*↑k=0-↑(6*k+2:Nat)+3 by omega,a.1]
  exact ⟨by simp,a.2.trans a.1⟩

theorem growth {w m : Nat} (h : Loop.Width w m) (k : Nat) :
    Loop.Width (s.reg q w k) (m+18+54*k) := by
  rw [show m+18+54*k=m+9*(6*k+2) by omega]
  exact Loop.width s.deck (slot q 0) h _

theorem persistent (w y t : Nat) (e : ∀i : Nat,s.pin q w t i=s.pin q y t i) : w=y :=
  (Loop.recover s.deck (slot q 0) s.deck (slot q 0) w y t e).2

theorem backgrounds :
    ∃b p : Nat,0<p ∧ b+p≤2^(96*n)+1 ∧
      (∀w y : Nat,∀i≥b,s.row q w (-1-↑(i+p:Nat))=s.row q y (-1-↑i)) ∧
      ∀w i : Nat,w≤i → s.row q w i=false := by
  obtain ⟨b,p,h,l,e⟩ := Loop.periodic s.deck
  refine ⟨b,p,h,by rwa [show 96*n=16*(6*n) by omega],?_,Loop.finite s.deck (slot q 0)⟩
  intro w y i hi
  have f (w k : Nat) : s.row q w (-1-↑k)=Loop.tape s.deck (slot q 0) k :=
    Loop.place s.deck (slot q 0) (seed w) _
  rw [f,f,e _ _ hi]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Logic.Trio.Source
