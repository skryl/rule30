import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetClockRun

/-!
Finite prefixes of the clock controller. The operand is loaded once and consecutive decrements reuse both digits.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 3000000

def feedAt (f : Op) (w : Bool) : Feed := fun i =>
  if i<10 then loadFeed w i else
  if i<42 then silence (i-10) else
  if i<55 then selectGate f (i-42) else clock (i-55)

def Reads (x : Row) (o d : Int) (t : Nat) (b h : Bool) (n : Nat) :=
  ∀j≤n,∃u v,number u v=(number b h+3*j)%4 ∧ Digits x o d (t+5*j) u v

def Active (x : Row) (o d : Int) (t : Nat) (b w : Bool) (f : Op) (n : Nat) :=
  cells x o d (t+10)=loaded b w ∧
  Digits x o d (t+95) b (f b w) ∧
  Reads x o d (t+95) b (f b w) n

variable {x : Row} {o d : Int} {t n : Nat} {b w : Bool} {f : Op}

theorem scheduled (p : block x o d t=home b)
    (a : Delivers x o d t (feedAt f w) (95+5*n)) :
    Active x o d t b w f n ∧
      ∀j≤n,∃u v,number u v=(number b (f b w)+3*j)%4 ∧
        Fits x o d (t+95+5*j) 27 (record u v) := by
  have e : cells x o d (t+10)=loaded b w := by
    apply ready p
    intro i l
    rw [a i (by omega),feedAt,if_pos l]
  have s : Delivers x o d (t+10) silence 32 := by
    intro i l
    rw [Nat.add_assoc,a _ (by omega),feedAt,if_neg (by omega),if_pos (by omega),
      show 10+i-10=i by omega]
  have g : Delivers x o d (t+10+32) (selectGate f) 13 := by
    intro i l
    rw [show t+10+32+i=t+(42+i) by omega,a _ (by omega),feedAt,
      if_neg (by omega),if_neg (by omega),if_pos (by omega),show 42+i-42=i by omega]
  have z : Delivers x o d (t+10+45) clock 40 := by
    intro i l
    rw [show t+10+45+i=t+(55+i) by omega,a _ (by omega),feedAt,
      if_neg (by omega),if_neg (by omega),if_neg (by omega),show 55+i-55=i by omega]
  have m := activate e s g z
  have q (j : Nat) (l : j≤n) : Delivers x o d (t+10+85) clock (5*j) := by
    intro i h
    rw [show t+10+85+i=t+(95+i) by omega,a _ (by omega),feedAt,
      if_neg (by omega),if_neg (by omega),if_neg (by omega),clock,clock,
      show (95+i-55)%5=i%5 by omega]
  refine ⟨⟨e,digits m,?_⟩,fun j l => countdown m (q j l)⟩
  intro j l
  obtain ⟨u,v,r,y⟩ := countdown m (q j l)
  exact ⟨u,v,r,digits y⟩

theorem closing (p : block x o d t=home b)
    (a : Delivers x o d t (feedAt f w) (95+5*(4*n+1))) :
    block x o d (t+(95+5*(4*n+1)))=home (!b) := by
  obtain ⟨u,v,r,y⟩ := (scheduled p a).2 _ (Nat.le_refl _)
  have l : u=(!b) := by
    unfold number at r
    generalize f b w=z at r
    cases b <;> cases u <;> cases v <;> cases z <;> simp [Bool.toNat] at r ⊢ <;> omega
  rw [show t+(95+5*(4*n+1))=t+95+5*(4*n+1) by omega,reset y,l]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown
