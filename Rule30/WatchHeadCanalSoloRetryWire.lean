import Rule30.WatchHeadCanalSoloRetryGate

/-! The first two high contacts are independent. When both are low
the third bit supplies a complementary pair at tick 22. A fixed
orientation bit selects which polarity will send the packet. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Retry
open Quick.Seven.Library
open Steer (Present)
open Packet (Has)
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
open Armed (A B C D F Prefix Live Launch Following Alarm Quiet Check closed beatAt)

def seed (idle v : Bool) :=
  (if idle then 0x1d66680ea9c7f2a else 0x18e6680ea9c7f2a) + v.toNat*2^58

def program (idle a b v : Bool) := seed idle v + a.toNat*2^34 + b.toNat*2^44

def pair (fire : Bool) := if fire then 0x9978ea9c7f2a else 0x5978ea9c7f2a
def fuse (fire : Bool) := if fire then 0x9f2a9c7f2a else 0xdf2a9c7f2a

variable {x : Row} {j : Int} {idle a b v fire : Bool}

theorem ports (h : Prefix x j 59 (program idle a b v)) :
    Ready x j a ∧ x (j+44)=b ∧ x (j+58)=v := by
  have g : ∀i a b v,Packet.agree 35 (program i a b v) (slot a)=true ∧
      (program i a b v).testBit 44=b ∧ (program i a b v).testBit 58=v := by decide +kernel
  obtain ⟨f,c,d⟩ := g idle a b v
  exact ⟨h.shorten (by decide) f,(h.packet 44 (by decide)).symm.trans c,
    (h.packet 58 (by decide)).symm.trans d⟩

theorem second (h : Prefix x j 59 (program idle false b v)) :
    Ready (run x 22) (j+2) b := by
  have g : ∀i b v,Packet.agree 45 (program i false b v) (feed b)=true := by decide +kernel
  exact (again (h.shorten (by decide) (g idle b v))).2.2

theorem wire (h : Prefix x j 59 (program idle false false v)) :
    Prefix (run x 22) (j+2) 48 (pair (v != idle)) := by
  rw [show (22:Nat)=11+11 by decide,run_add,show j+2=j+1+1 by omega]
  cases idle <;> cases v
  · have z := h.forced (show Check 59 (program false false false false)
      54 [0x20367b2a9c7f2a] by decide +kernel)
    exact z.forced (by decide +kernel)
  · have z := h.forced (show Check 59 (program false false false true)
      53 [0x10367b2a9c7f2a] by decide +kernel)
    exact z.forced (by decide +kernel)
  · have z := h.forced (show Check 59 (program true false false false)
      53 [0x10367b2a9c7f2a] by decide +kernel)
    exact z.forced (by decide +kernel)
  have z := h.forced (show Check 59 (program true false false true)
    54 [0x20367b2a9c7f2a] by decide +kernel)
  exact z.forced (by decide +kernel)

theorem pairCells (h : Prefix x j 48 (pair fire)) :
    Ready x j false ∧ x (j+46)=(!fire) ∧ x (j+47)=fire := by
  have g : ∀b,Packet.agree 35 (pair b) (slot false)=true ∧
      (pair b).testBit 46=(!b) ∧ (pair b).testBit 47=b := by decide +kernel
  obtain ⟨f,c,d⟩ := g fire
  exact ⟨h.shorten (by decide) f,(h.packet 46 (by decide)).symm.trans c,
    (h.packet 47 (by decide)).symm.trans d⟩

theorem mature (h : Prefix x j 48 (pair fire)) :
    Prefix (run x 11) (j+1) 40 (fuse fire) := by
  apply h.forced
  cases fire <;> decide +kernel

theorem terminal (h : Prefix x j 59 (program idle false false v)) :
    Prefix (run x 33) (j+3) 40 (fuse (v != idle)) := by
  rw [show (33:Nat)=22+11 by decide,run_add,show j+3=j+2+1 by omega]
  exact mature (wire h)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Retry
