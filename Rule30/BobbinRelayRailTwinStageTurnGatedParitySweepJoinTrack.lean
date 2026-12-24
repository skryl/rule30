import Rule30.BobbinRelayRailTwinStageTurnGatedParitySweepJoin

/-!
The moving head independently detects the first packet and enters the westward scan.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Sweep.Mark.Join
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

variable {x : Row} {t s d : Nat} {p c : Bool}

theorem before (h : Head.Front x (-951) t p c) (e : s≤t) :
    reader x s=(cursor x s,.wait) := by
  induction s with
  | zero => rfl
  | succ s ih =>
    have g : sense (Head.reads (Rule30.run x s) (cursor x s))=none := by
      change sense (Head.sense x (-951) s)=none
      simp [sense,h.2.1 s e]
    rw [reader,ih (by omega)]
    dsimp only [control]
    rw [g]
    rfl

theorem detected (h : Head.Front x (-951) t p c) :
    sense (Head.reads (Rule30.run x t) (cursor x t))=some p := by
  change sense (Head.sense x (-951) t)=some p
  cases p with
  | false =>
    have a (b : Bool) : Head.sense x (-951) t true b=false :=
      Bool.eq_false_iff.mpr fun u => Bool.noConfusion (h.2.2 true b u).1
    cases c <;> simp [sense,h.1,a]
  | true => cases c <;> simp [sense,h.1]

theorem stepEntry (z : Int) (p : Bool) (d : Nat) :
    entry z p (d+1)=entry z p d+stride p d := by
  unfold entry stride
  cases p <;> simp
  · omega
  split <;> omega

theorem traveling (h : Head.Front x (-951) t p c) (a : 1≤d) (b : d≤21) :
    reader x (t+d)=(entry (cursor x t) p d,mode p d) := by
  induction d with
  | zero => omega
  | succ d ih =>
    rw [←Nat.add_assoc,reader,stepEntry]
    by_cases u : d=0
    · subst d
      rw [Nat.add_zero,before h (Nat.le_refl _)]
      dsimp only [control]
      rw [detected h,show entry (cursor x t) p 0=cursor x t by simp [entry]]
    rw [ih (by omega) (by omega),mode,dif_pos (by omega)]
    rfl

theorem ready (h : Head.Front x (-951) t p c) :
    reader x (date t 0)=(position (cursor x t) p 0,.sweep p (bounded 0)) := by
  rw [date,Nat.add_zero,traveling h (by decide) (by decide),position,
      Int.natCast_zero,Int.mul_zero,Int.sub_zero]
  rfl

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Sweep.Mark.Join
