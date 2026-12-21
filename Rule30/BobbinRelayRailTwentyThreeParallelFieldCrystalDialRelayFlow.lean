import Rule30.BobbinRelayRailTwentyThreeParallelFieldCrystalDialRelay

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
Forward execution of the live full-adder stage. The two partial traces
and receiver preparation are independent of every operand, including
the received bit and a possible test intervention on the new carry.
-/

namespace Field.Crystal.Dial
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r l m w j : Nat} {u v z a b : Trace}

namespace RelayAdder
open Adder Pair.BoundaryPulse
variable {a₁ b₁ c₁ : Bool}

theorem start (h : Mark x n (register c₁)) (d : drop x n=load a₁ b₁ s) :
    let y := steps x 10
    y (n+6)=sum a₁ b₁ c₁ ∧ y (n+8)=carryBit a₁ b₁ c₁ ∧
    Window y n 51 (first a₁ b₁ c₁).testBit ∧ drop y (n+51)=Repeat.unscan after s := by
  have u : Future x n ((init c₁).reverse++(register c₁).drop 10) := by
    rw [init,List.reverse_reverse,List.take_append_drop]
    exact h.future
  have v := (Live.split u).1
  rw [At,show (init c₁).length=10 by cases c₁ <;> rfl] at v
  obtain ⟨p,z⟩ := Stage.unpack d
  have g : ∀j<51,drop (steps x 10) n j=(first a₁ b₁ c₁).testBit j := by
    intro j l
    rw [Repeat.before,v,fillLocalMany (x:=drop x n) p _ _ l,Repeat.many_ok]
    rfl
  obtain ⟨k,a,b⟩ := certify a₁ b₁ c₁
  refine ⟨(g 6 (by decide)).trans a,(g 8 (by decide)).trans b,g,?_⟩
  dsimp only
  have t : trace (steps x 10) (n+51) 10=before := by rw [Profile.step,v,Profile.cover g,k]
  rw [Repeat.before,t,z,Repeat.packed]

theorem bare (w : Nat) (j : Nat) :
    steps w.testBit j=(Repeat.manyBits (List.replicate j cold) w).testBit := by
  have g := Repeat.before w.testBit 0 j
  rwa [Hidden.zero,Hidden.zero,Profile.begin,Repeat.many_ok] at g

theorem resume (d : Window x n 51 (first a₁ b₁ c₁).testBit)
    (e : drop x (n+51)=Repeat.unscan after s) (z : Bool) :
    let y := steps (Isolate.change x n z) 25
    y (n+50)=(!z) ∧ drop y (n+51)=s := by
  have b : Window (Isolate.change x n z) n 51 (Isolate.edit z (first a₁ b₁ c₁)).testBit := by
    intro j l
    rw [Isolate.change,RingScan.replace,Isolate.edited,d _ l]
    simp
  have c : drop (Isolate.change x n z) (n+51)=Repeat.unscan after s := by
    rw [←e]
    funext j
    rw [drop,Isolate.change,RingScan.replace,if_neg (by omega)]
    rfl
  obtain ⟨g,f⟩ := receiver a₁ b₁ c₁ z
  have t : trace (steps (Isolate.change x n z) 25) (n+51) 25=after := by
    rw [historyEq (w:=49) b (by decide)]
    exact (Profile.launch (y:=(second a₁ b₁ c₁ z).testBit)
      (fun _ _ => congrFun (bare _ _) _) 25).trans g
  refine ⟨?_,?_⟩
  · rw [line b (by decide) (by decide),bare]
    exact f
  rw [Repeat.before,t,c,Repeat.packed]

theorem selected (h : Mark x n (register c₁)) (d : drop x n=load a₁ b₁ s) (z : Bool) :
    let y := steps (Isolate.change (steps x 10) n z) 25
    y (n+50)=(!z) ∧ drop y (n+51)=s := by
  obtain ⟨_,_,p,e⟩ := start h d
  exact resume p e z

theorem natural (h : Mark x n (register c₁)) (d : drop x n=load a₁ b₁ s) :
    steps x 10 (n+6)=sum a₁ b₁ c₁ ∧ steps x 10 (n+8)=carryBit a₁ b₁ c₁ ∧
    steps x 35 (n+50)=(!carryBit a₁ b₁ c₁) ∧ drop (steps x 35) (n+51)=s := by
  obtain ⟨f,g,_,_⟩ := start h d
  have e : Isolate.change (steps x 10) n (carryBit a₁ b₁ c₁)=steps x 10 := by
    funext j
    rw [Isolate.change,RingScan.replace]
    split
    · rename_i u;rw [u];exact g.symm
    rfl
  have v := selected h d (carryBit a₁ b₁ c₁)
  rw [e,←steps_add] at v
  exact ⟨f,g,v⟩

end RelayAdder

end Field.Crystal.Dial

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
