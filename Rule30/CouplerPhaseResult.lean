import Rule30.CouplerPhase

/-! The lower bound holds on the actual input installation.
The reader sees the column beginning at its first high. -/
namespace Rule30.Coupler.Phase
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass hiding bit east
open Queue.Fast (Clock)
open Ruler (frame)
open QueueVeto.Stride (density oddPart)
set_option maxHeartbeats 340000
set_option maxRecDepth 5200
set_option Elab.async false
open Queue.Flare.Mill (slide slideRun)
open Chorus (Wake)
open Queue.Flare.Focus (train rawOrigin age aged agedLoaded)
open Queue.Fast (raw)
open Queue.Flare (Base bit)
open QueueVeto.FuseLine (live)
open DoubleRelay.Bobbin
open Return (prog)
open Current (epoch)
open Badge (yard setup code boot panel endAt tip)
open Chorus (testAt speed scar)

open Queue.Flare (inspect interior)
variable (p : CTS.Program) (u : Word)

def absolute : Clock where
  x := (code p).row u
  d := tip p u
  P := 1
  E := 0
  H := by
    intro i l
    have e := (Badge.edge (Badge.begins p u)).2
    have h := Pulse.dark e 1
    by_cases b : tip p u<i
    · rw [h.2 _ b,e _ b]
    rw [show i=tip p u by omega]
    exact h.1
  B j := (tip p u-inspect 0 (2^j)).toNat
  L j := by
    have z : Base ((code p).row u) 0 47 := by
      intro i h
      rw [Badge.installed,Badge.west _ _ _ h,Int.sub_zero]
    have v : 0≤tip p u := by unfold tip endAt Badge.offset;omega
    have y := interior 0 (2^j)
    rw [Nat.one_mul,show tip p u-↑(tip p u-inspect 0 (2^j)).toNat=inspect 0 (2^j) by omega]
    exact z.changed j

def column (t i : Nat) := run ((code p).row u) (t+i) (tip p u+↑t)
def delay (k : Nat) := (absolute p u).distance k

theorem matchesColumn (t i : Nat) : column p u t i=samples (absolute p u) t i := by
  have e : (absolute p u).row t=slide (run ((code p).row u) t) t := by
    rw [Clock.row,show (absolute p u).P=1 from rfl,Nat.one_mul]
    rfl
  rw [column,run_add,samples,e,slideRun]
  rfl

theorem wakes (t : Nat) : Wake ((code p).row u) (tip p u+↑t) t :=
  Badge.wake (Badge.begins p u) t

theorem iffPhase (t v k : Nat) :
    (∀i≤delay p u k,column p u t i=column p u v i) ↔ t%2^(k+1)=v%2^(k+1) := by
  rw [←sharp (absolute p u),Same]
  simp only [matchesColumn,delay,Nat.lt_succ_iff]

theorem minimal (t k : Nat) :
    (∀i<delay p u k,column p u (t+2^k) i=column p u t i) ∧
      column p u (t+2^k) (delay p u k)≠column p u t (delay p u k) := by
  simp only [matchesColumn,delay]
  exact first _ _ _

def probe (k r : Nat) (stream : Nat → Bool) :=
  (List.range (delay p u k+1)).all fun i => stream i == column p u r i

theorem measured (t k r : Nat) :
    probe p u k r (column p u t)=true ↔ t%2^(k+1)=r%2^(k+1) := by
  rw [←iffPhase p u]
  simp only [probe,List.all_eq_true,List.mem_range,Nat.lt_succ_iff,beq_iff_eq]

end Rule30.Coupler.Phase
