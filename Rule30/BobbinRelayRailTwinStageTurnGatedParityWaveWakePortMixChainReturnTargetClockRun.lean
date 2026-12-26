import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetClockCode

/-!
Physical words retained at fixed lanes and decremented modulo four every five ticks.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 1600000

def number (b h : Bool) := b.toNat + 2*h.toNat

def Digits (x : Row) (o d : Int) (t : Nat) (b h : Bool) :=
  rail x o t (d+3)=b ∧ rail x o t (d+26)=h

variable {x : Row} {o d : Int} {t n : Nat} {b w h : Bool} {f : Op}

theorem digits (a : Fits x o d t 27 (record b h)) : Digits x o d t b h := by
  have l := a 3 (by decide)
  have r := a 26 (by decide)
  cases b <;> cases h
  · exact ⟨l.2 (by decide),r.2 (by decide)⟩
  · exact ⟨l.2 (by decide),r.1 (by decide)⟩
  · exact ⟨l.1 (by decide),r.2 (by decide)⟩
  exact ⟨l.1 (by decide),r.1 (by decide)⟩

theorem reset (a : Fits x o d t 27 (record b h)) : block x o d t=home b := by
  have p := (digits a).1
  have l := a 0 (by decide)
  rw [show d+↑(0:Nat)=d by omega] at l
  have m := a 1 (by decide)
  have r := a 2 (by decide)
  have u : rail x o t d=true := by cases b <;> cases h <;> exact l.1 (by decide)
  have v : rail x o t (d+1)=true := by cases b <;> cases h <;> exact m.1 (by decide)
  have w : rail x o t (d+2)=false := by cases b <;> cases h <;> exact r.2 (by decide)
  rw [block,p,u,v,w];rfl

theorem activate (a : cells x o d t=loaded b w)
    (p : Delivers x o d t silence 32) (q : Delivers x o d (t+32) (selectGate f) 13)
    (r : Delivers x o d (t+45) clock 40) :
    Fits x o d (t+85) 27 (record b (f b w)) := by
  have e := driven (beginAt a) p
  have y := driven e q
  have z := driven y r
  rw [show deliver (deliver (deliver (initial b w) silence 32) (selectGate f) 13) clock 40 =
    record b (f b w) from change f b w] at z
  exact z

theorem countdown (a : Fits x o d t 27 (record b h))
    (p : Delivers x o d t clock (5*n)) :
    ∃u v,number u v=(number b h+3*n)%4 ∧
      Fits x o d (t+5*n) 27 (record u v) := by
  induction n with
  | zero =>
    refine ⟨b,h,?_,a⟩
    cases b <;> cases h <;> rfl
  | succ n ih =>
    obtain ⟨u,v,z,k⟩ := ih (fun i r => p i (by omega))
    have r : Delivers x o d (t+5*n) clock 5 := by
      intro i l
      rw [Nat.add_assoc,p _ (by omega),clock,clock,
        show (5*n+i)%5=i%5 by omega]
    refine ⟨!u,(!u) ^^ v,?_,?_⟩
    · have a : number (!u) ((!u) ^^ v)=(number u v+3)%4 := by
        cases u <;> cases v <;> rfl
      rw [a,z];omega
    have e := driven k r
    rw [decrement] at e
    rw [show t+5*(n+1)=t+5*n+5 by omega]
    exact e

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown
