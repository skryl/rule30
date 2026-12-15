import Rule30.HiddenTileTurnRun
import Rule30.HiddenTileDifferenceClock

/-!
An arriving population pulse reads one of two physically present
operand cells. Four 30-site templates have idle period 34 under
the period-17 input. A one-site diagnostic can exchange the
selector or either operand. The upper suffix is unrestricted.
-/
namespace Rule30.HiddenTile.Selector
open Ruler (frame)
open Pace (seam)

def word (a b s : Bool) : Nat :=
  match a,b,s with
  | false,false,false => 0x2c80aaa2
  | false,false,true => 0x2c80aa1b
  | true,false,false => 0x1c6e79d3
  | true,false,true => 0x1c6e79db
  | false,true,false => 0x1eb202b5
  | false,true,true => 0x1eb202bd
  | true,true,false => 0x1eb381f7
  | true,true,true => 0x1eb3830b

def action (a b s : Bool) := if s then b else a

inductive Probe where
  | ordinary | select | first | second
  deriving DecidableEq

def mask : Probe → Nat
  | .ordinary => 0
  | .select => 2^3
  | .first => 2^8
  | .second => 2^20

def out (a b s : Bool) : Probe → Bool
  | .ordinary => action a b s
  | .select => action a b (!s)
  | .first => action (!a) b s
  | .second => action a (!b) s

def test (a b s : Bool) (r : Probe) := word a b s ^^^ mask r

def finish (k v : Nat) (b : Bool) :=
  let u := Turn.path (k,v) 31
  decide (1≤u.1 ∧ u.2%2=b.toNat)

def check (b : Bool) : Nat → Nat → Nat → Bool
  | 0,k,v => finish k v b
  | fuel+1,k,v => finish k v b ||
      (check b fuel (k+1) (v%2^k) && check b fuel (k+1) (2^k+v%2^k))

theorem success {x : Row} {j : Int} {k v : Nat} {b : Bool}
    (g : Strip x j k v) (e : finish k v b=true) : frame x 31 j=b := by
  have h : Turn.Present x j 0 (k,v) := by unfold Turn.Present;rw [Ruler.origin];exact g
  have p := Turn.pathStep h 31
  rw [finish,decide_eq_true_eq] at e
  have a := (show Strip (frame x 31) j _ _ from p).trim (m:=1) e.1 e.2 0 (by decide)
  rw [Int.natCast_zero,Int.add_zero] at a
  exact a.trans (by cases b <;> rfl)

theorem sound {x : Row} {j : Int} {k v f : Nat} {b : Bool}
    (g : Strip x j k v) (e : check b f k v=true) : frame x 31 j=b := by
  induction f generalizing k v with
  | zero => exact success g e
  | succ f ih =>
    rw [check,Bool.or_eq_true,Bool.and_eq_true] at e
    rcases e with a|⟨l,r⟩
    · exact success g a
    exact g.branch.elim (fun h => ih h l) (fun h => ih h r)

def tips : List Nat := [0xad4,0x2ad4,0xaad4,0xead4]

theorem possible : ∀i : Fin seam.count,
    16≤seam.width i.val ∧ seam.value i.val%2^16∈tips := by decide +kernel

theorem readers : ∀a b s, (word a b s).testBit 3=s ∧
    (word a b s).testBit 8=a ∧ (word a b s).testBit 20=b := by decide +kernel

theorem small (a b s : Bool) (r : Probe) : test a b s r<2^30 := by
  cases r <;> cases a <;> cases b <;> cases s <;> decide +kernel

def safe (r : Probe) := ∀a b s,tips.all
  (fun u => check (out a b s r) 12 46 (2^30*u+test a b s r))=true

set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem checked (r : Probe) : safe r := by
  cases r <;> unfold safe <;> decide +kernel

end Rule30.HiddenTile.Selector
