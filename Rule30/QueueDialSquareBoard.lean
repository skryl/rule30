import Rule30.QueueDialSquare
import Rule30.CompassBellApertureSevenSoundPortVertical

/-! Thirty-one cells with two literal inputs, a fixed header and
no backward preparation. Both successful packets have a one-cell
veto precisely on the final generated head. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Square
open Tower.Sentry.Canal
open Fast (Top)
open Ruler (frame)
open Flare.Focus.Path (live)
open Watched.Control.Motion.Vault (Ray.walk)

def code (x y : Bool) : Nat := 0x7402469c ^^^ (x.toNat <<< 16) ^^^ (y.toNat <<< 27)
def row (x y : Bool) := lay 0 0 (code x y)
def encoding := encode (fun _ => 0) fun w => code (w[1]?.getD false) (w.getLast?.getD false)
def pin (x : Bool) : Nat := if x then 24 else 17
def pos (x : Bool) : Int := ↑(pin x+readTime x)
def contact (x : Bool) : Nat := if x then 0x960c6fc91b8fb2e7 else 0x8edd4f93dc5203002dae34d
def fork (x : Bool) := lay 0 (readTime x) (contact x ^^^ 2^(pin x+readTime x-1))
def packetTime (x : Bool) := emptyTime x+227

variable (x y : Bool)

theorem placed : encoding.row (tape x y)=row x y := by
  rw [encoding,Tower.Sentry.Canal.encoded]
  cases x <;> rfl

theorem literal :
    row x y 17=x ∧ row x y 28=y ∧
    ∀i:Int,i≠17 → i≠28 → row x y i=row false false i := by
  refine ⟨by cases x <;> cases y <;> decide,by cases x <;> cases y <;> decide,?_⟩
  intro i a b
  rw [row,row,lay,lay]
  split
  · rfl
  simp only [code,Nat.testBit_xor,Nat.testBit_shiftLeft]
  have u (n : Nat) (p : Bool) (h : (i-0-1).toNat≠n) :
      (decide (n≤(i-0-1).toNat) && p.toNat.testBit ((i-0-1).toNat-n))=false := by
    by_cases q : n≤(i-0-1).toNat
    · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by cases p <;> decide : p.toNat<2^1)
        (Nat.pow_le_pow_right (by decide) (by omega))),Bool.and_false]
    rw [decide_eq_false q,Bool.false_and]
  rw [u _ _ (by omega),u _ _ (by omega),u _ _ (by omega),u _ _ (by omega)]

theorem installed : Top (row x y) 1 (code x y) := Tower.Sentry.Canal.upper _ _ _

def clock (x y : Bool) : Fast.Clock where
  x := row x y
  d := 31
  P := 1
  E := Binary.age 0 (tape x y)
  B j := witness 0 31 (2^j)
  H := by
    have h := (installed x y).higher 30
    rw [show code x y>>>30=1 by cases x <;> cases y <;> decide] at h
    exact h.returns (k:=0) (P:=1) (by decide)
  L j := by
    rw [Nat.one_mul]
    exact (lower _ _ _).changed 31 j

theorem loaded : Binary.Loaded (clock x y) machine := by
  have h : (List.ofFn fun i:Fin (Fast.raw machine).length =>
      (code x y).testBit (30+i.val))=Fast.raw machine := by
    cases x <;> cases y <;> decide +kernel
  apply Eq.trans _ h
  unfold Binary.table
  apply congrArg List.ofFn
  funext i
  rw [←installed]
  change row x y (31+↑i.val)=_
  congr 1
  omega

theorem advance (k : Nat) (l : live machine (tape x y) (k+1)) :
    let c := clock x y
    let n := elapsed x y k
    let s := state x y k
    Binary.State c s n ∧ Binary.parse c 3 (c.row n) k s.tape=true ∧
    ∃ r,0<r ∧ (∀z,Binary.Move c [2,1] (c.row n) z ↔ z=r) ∧
      n+r=elapsed x y (k+1) ∧ Binary.State c (CTS.next s) (n+r) :=
  Binary.move (loaded x y) rfl l

theorem address (q : x≠y) : (clock x y).tap (command x+1)=↑(pin x) := by
  have h := (installed x y).higher (pin x-1)
  rw [show (1:Int)+↑(pin x-1:Nat)=↑(pin x) by cases x <;> decide] at h
  apply (clock x y).locate h
  change Ray.walk _ (1*2^(command x+1))=_
  cases x <;> cases y <;> simp at q <;> decide +kernel

set_option maxRecDepth 14000
set_option maxHeartbeats 7000000

theorem arrive (q : x≠y) : run (row x y) (readTime x)=lay 0 (readTime x) (contact x) := by
  have h : inspect (fun _ z => z==contact x) (readTime x) 0 (code x y)=true := by
    cases x <;> cases y <;> simp at q <;> decide +kernel
  obtain ⟨_,z,p,r⟩ := inspected h 0
  rw [beq_iff_eq] at p
  rw [row,r,p,Nat.zero_add]

theorem flip (q : x≠y) (i : Int) :
    fork x i=(run (row x y) (readTime x) i ^^ decide (i=pos x)) := by
  rw [arrive x y q,fork,lay,lay]
  by_cases g : i≤0
  · have h : i≠pos x := by unfold pos pin readTime;split <;> omega
    simp [g,h]
  rw [if_neg g,if_neg g,Nat.testBit_xor,Nat.testBit_two_pow]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  unfold pos pin readTime
  split <;> omega

theorem packet (q : x≠y) :
    trace (row x y) 0 0 (packetTime x) ∧ Tower.Sentry.Canal.Pulse (run (row x y) (packetTime x)) 0 := by
  apply Tower.Sentry.Canal.signal
  cases x <;> cases y <;> simp at q <;> decide +kernel

theorem quiet : Off (row x x) 0 := by
  apply Tower.Sentry.Canal.silent (k:=364)
  cases x <;> decide +kernel

theorem veto : Off (fork x) 0 := by
  apply Tower.Sentry.Canal.silent (k:=364-readTime x)
  cases x <;> decide +kernel

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Square
