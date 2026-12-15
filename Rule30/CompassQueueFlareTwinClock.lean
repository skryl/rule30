import Rule30.CompassQueueFlareTwinResult

/-! A compact 32-tick raw header for the growing program. The
two independent inputs are precisely Queue taps one and four.
All four upper words come from the same calibrated origin. -/
namespace Rule30.ForwardLoom.Switch.Twin
open Rotor.Front.Pair.Compass.Queue (launch)
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Fast (Top Clock raw)
open Growth (program)
open Watched.Control.Motion.Vault (Ray.walk)
open Ruler (frame)
open Toggle (atSite)

variable (w : Tape) (b c : Bool)

def left := Probe.site0 w 5

theorem plate : Base (board w b c) (left w) 124 := by
  intro i hi
  rw [board,Toggle.join,if_pos (by
    unfold Toggle.ray due;dsimp [left,Probe.site0,Probe.due] at hi;omega),
    Toggle.below _ _ (by unfold due;dsimp [left,Probe.site0,Probe.due] at hi;omega),Toggle.plain]
  apply same
  dsimp [left,Probe.site0,Probe.due,due]
  omega

theorem wall : Base (board w b c) (left w-77) 47 := by
  intro i hi
  rw [plate _ _ _ _ (by omega)]
  apply same
  omega

theorem top : Top (board w b c) (cut w) (bits b c) := by
  intro i
  rw [higher _ _ _ _ (by omega),show (cut w+↑i-cut w).toNat=i by omega]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem checks :
    let y := bits b c
    Ray.walk y 32>>>13=y>>>13 ∧ Ray.walk y 512=y ^^^ 1 ∧
    Ray.walk (y>>>6) 64=(y>>>6) ^^^ 1 ∧
    (List.ofFn fun i : Fin (raw program).length =>
      (Ray.walk y 31).testBit (13+1+i.val))=raw program ∧
    y<2^22 ∧ y.testBit 6=b ∧ y.testBit 0=c ∧
    Ray.walk 0x3eb886 (32*(launch 0 [b,c]%32))=y := by
  cases b <;> cases c <;> decide +kernel

def clock (e : Nat) : Clock where
  x := board w b c
  d := cut w+13
  P := 32
  E := e
  H := (top w b c).returns (checks b c).1
  B j := (cut w+13-inspect (left w-77) (2^(5+j))).toNat
  L j := by
    have h := interior (left w-77) (2^(5+j))
    have a : left w≤cut w := by
      dsimp [left,Probe.site0,cut,atSite,site];omega
    rw [show 32*2^j=2^(5+j) from (Nat.pow_add 2 5 j).symm,
      show cut w+13-↑(cut w+13-inspect (left w-77) (2^(5+j))).toNat=
        inspect (left w-77) (2^(5+j)) by omega]
    exact (wall w b c).changed _

variable (e : Nat)

set_option maxRecDepth 4096 in
theorem loaded : (clock w b c e).Loaded program := by
  apply Eq.trans _ (checks b c).2.2.2.1
  unfold Clock.table
  congr 1
  funext i
  rw [←(top w b c).run 31 (13+1+i.val)]
  change frame _ 31 (cut w+13+1+↑i.val)=_
  congr 1
  omega

theorem taps :
    let q := clock w b c e
    q.tap 1=cut w+6 ∧ q.tap 4=cut w ∧ q.x (q.tap 1)=b ∧ q.x (q.tap 4)=c := by
  let q := clock w b c e
  have l : q.tap 1=cut w+6 := q.locate ((top w b c).higher 6) 1 (checks b c).2.2.1
  have r : q.tap 4=cut w := q.locate (top w b c) 4 (checks b c).2.1
  dsimp only
  refine ⟨l,r,?_,?_⟩
  · rw [l]
    exact ((top w b c) 6).trans (checks b c).2.2.2.2.2.1
  rw [r]
  have h := ((top w b c) 0).trans (checks b c).2.2.2.2.2.2.1
  simpa only [Int.natCast_zero,Int.add_zero] using h

theorem blank (i : Int) (l : cut w+22≤i) : board w b c i=false := by
  rw [higher _ _ _ _ (by omega)]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (checks b c).2.2.2.2.1
    (Nat.pow_le_pow_right (by decide) (by omega)))

theorem origin (u : List Bool) : bits b c=Ray.walk 0x3eb886 (32*(launch 0 (b::c::u)%32)) := by
  rw [←(checks b c).2.2.2.2.2.2.2]
  simp [Rotor.Front.Pair.Compass.Queue.formula,Rotor.Front.Pair.Compass.Queue.body]
  congr 1 <;> omega

end Rule30.ForwardLoom.Switch.Twin
