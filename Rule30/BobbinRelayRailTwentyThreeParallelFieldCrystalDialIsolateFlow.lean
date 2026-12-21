import Rule30.BobbinRelayRailTwentyThreeParallelFieldCrystalDialIsolate

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
A common preparation consumes the two certified histories. A caller
supplies any suffix and gets that suffix back exactly, at the same time
and place in all cases. No stored copy of the arithmetic answer occurs
in the preparation.
-/

namespace Field.Crystal.Dial
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r l m w j : Nat} {u v z a b : Trace}

namespace Isolate
open Rule30.Grid.Revisit.Visit Adder
variable {a₁ b₁ c₁ : Bool}

def load (a b c : Bool) (s : Tape) :=
  Rec.concat (bits a b c).testBit 61 (Repeat.unscan before (Repeat.unscan after s))

theorem cross {j : Nat} {t : Trace} (e : trace (steps x j) n j=t)
    (h : Window x n 61 w.testBit) :
    Window (steps x j) n 61 (Repeat.manyBits t w).testBit ∧
    trace (steps x j) (n+61) j=walk t (Repeat.manyBits t w).testBit 61 := by
  have g : ∀i<61,drop (steps x j) n i=(Repeat.manyBits t w).testBit i := by
    intro i l
    rw [Repeat.before,e,fillLocalMany (x:=drop x n) h _ _ l,Repeat.many_ok]
  exact ⟨g,by rw [Profile.step,e,Profile.cover g]⟩

theorem beginFlow (h : Distance x n 6) (d : drop x n=load a₁ b₁ c₁ s) :
    let y := steps x 24
    Distance y n 4 ∧ Window y n 61 (first a₁ b₁ c₁).testBit ∧
    y (n+8)=carryBit a₁ b₁ c₁ ∧ drop y (n+61)=Repeat.unscan after s := by
  obtain ⟨h₁,h₂⟩ := Distance.split (i:=2) (j:=4) h
  obtain ⟨p,r⟩ := Stage.unpack d
  obtain ⟨u,q⟩ := cross (j:=24) (t:=stack 2) h₁ p
  obtain ⟨e,f⟩ := source a₁ b₁ c₁
  refine ⟨h₂,u,(u 8 (by decide)).trans f,?_⟩
  dsimp only
  rw [Repeat.before,q.trans e,r,Repeat.packed]

def change (x : Tape) (n : Nat) (z : Bool) := RingScan.replace x (n+8) z

theorem resume (hn : 2≤n) (h : Distance x n 4)
    (d : Window x n 61 (first a₁ b₁ c₁).testBit)
    (e : drop x (n+61)=Repeat.unscan after s) (z : Bool) :
    let y := steps (change x n z) 40
    y (n+60)=(!z) ∧ drop y (n+61)=s := by
  have a : Distance (change x n z) n 4 := by
    have g := Race.Guard.agree (y:=change x n z) hn h.future (fun j l =>
      (if_neg (by omega : ¬j=n+8)).symm)
    rw [Future,List.length_reverse,List.reverse_reverse,stack,train_size] at g
    exact g
  have b : Window (change x n z) n 61 (edit z (first a₁ b₁ c₁)).testBit := by
    intro j l
    rw [change,RingScan.replace,edited,d _ l]
    simp
  have c : drop (change x n z) (n+61)=Repeat.unscan after s := by
    rw [←e]
    funext j
    rw [drop,change,RingScan.replace,if_neg (by omega)]
    rfl
  have t : trace (steps (change x n z) 48) n 48=Quad.Pulse.Beat.Toggle.strip (12*4) := by
    rw [Quad.Pulse.Beat.Toggle.multiple];exact a
  obtain ⟨u,q⟩ := cross (j:=40) (Quad.Pulse.Beat.Toggle.early t (by decide)) b
  obtain ⟨g,f⟩ := fan a₁ b₁ c₁ z
  exact ⟨(u 60 (by decide)).trans f,by rw [Repeat.before,q.trans g,c,Repeat.packed]⟩

theorem selected (hn : 2≤n) (h : Distance x n 6) (d : drop x n=load a₁ b₁ c₁ s) (z : Bool) :
    let y := steps (change (steps x 24) n z) 40
    y (n+60)=(!z) ∧ drop y (n+61)=s := by
  obtain ⟨a,b,_,c⟩ := beginFlow h d
  exact resume hn a b c z

theorem natural (hn : 2≤n) (h : Distance x n 6) (d : drop x n=load a₁ b₁ c₁ s) :
    steps x 24 (n+8)=carryBit a₁ b₁ c₁ ∧
    steps x 64 (n+60)=(!carryBit a₁ b₁ c₁) ∧ drop (steps x 64) (n+61)=s := by
  have g := (beginFlow h d).2.2.1
  have e : change (steps x 24) n (carryBit a₁ b₁ c₁)=steps x 24 := by
    funext j
    rw [change,RingScan.replace]
    split
    · rename_i u;rw [u];exact g.symm
    rfl
  have f := selected hn h d (carryBit a₁ b₁ c₁)
  rw [e,←steps_add] at f
  exact ⟨g,f⟩

end Isolate

end Field.Crystal.Dial

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
