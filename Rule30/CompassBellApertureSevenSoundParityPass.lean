import Rule30.CompassBellApertureSevenSoundBalance

/-! One writes the answer at phase one or phase three.
The remaining zeros bring it to the same command on every input. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Balance
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Latch
open Parity (Span config zeros join)
open SparseTag (Bits)

theorem skip (k r : Nat) (v : Bits) :
    Span (config k (List.replicate r false++v)) r (config (k+r) v) 0 := by
  induction r generalizing k with
  | zero => exact ⟨rfl,fun i h => by omega,rfl⟩
  | succ r ih =>
    rw [List.replicate_succ,List.cons_append,show r+1=1+r by omega,
      show k+(1+r)=k+1+r by omega]
    apply join (u:=0) (v:=0) _ (ih (k+1))
    refine ⟨Parity.turn ..,?_,?_⟩
    · intro i h
      rw [show i=0 by omega,iterateSource]
      exact fun e => Bool.false_ne_true (Option.some.inj e.2)
    simp [Parity.tally,config]

theorem emit (w v : Bits) :
    Span (config (zeros w) (true::v)) 1 (config (zeros w+1) (v++[Parity.parity w])) 1 := by
  have q := (Parity.many w).2.2
  cases h : Parity.parity w <;> rw [h] at q <;> simp at q
  · rw [show config (zeros w) (true::v)=config 1 (true::v) by simp [config,q],
      show config (zeros w+1) (v++[false])=config 2 (v++[false]) by
        simp [config,show (zeros w+1)%4=2 by omega]]
    refine ⟨rfl,?_,rfl⟩
    intro i g
    rw [show i=0 by omega]
    exact fun m => (by decide : (1:Nat)≠0) (congrArg Fin.val m.1)
  rw [show config (zeros w) (true::v)=config 3 (true::v) by simp [config,q],
    show config (zeros w+1) (v++[true])=config 0 (v++[true]) by
      simp [config,show (zeros w+1)%4=0 by omega]]
  refine ⟨by simp [iterateSource,CTS.next,config,Parity.prog];decide,?_,rfl⟩
  intro i g
  rw [show i=0 by omega]
  exact fun m => (by decide : (3:Nat)≠0) (congrArg Fin.val m.1)

theorem pass (w : Bits) :
    Span (Parity.initial (mid w)) (8*w.length+4) (Parity.initial [Parity.parity w]) 1 := by
  have a := skip 0 (zeros w) (true::List.replicate (rest w) false)
  rw [Nat.zero_add] at a
  have g := join (join a (emit w _)) (skip (zeros w+1) (rest w) [Parity.parity w])
  rw [(counts w).2.1,show config (8*w.length+4) [Parity.parity w]=config 0 [Parity.parity w] by
    simp [config,show (8*w.length+4)%4=0 by omega]] at g
  rw [mid,Parity.middle,List.append_assoc]
  exact g

theorem history (w : Bits) :
    Span (Parity.initial (tape w)) (24*w.length+16)
      (Parity.initial [Parity.parity w]) (6*w.length+5) := by
  have g := join (generation w) (pass w)
  rw [width,show 16*w.length+12+(8*w.length+4)=24*w.length+16 by omega] at g
  exact g

end Rule30.Watched.Control.Seven.Edge.Sound.Balance
