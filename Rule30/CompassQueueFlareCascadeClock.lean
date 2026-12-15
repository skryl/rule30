import Rule30.CompassQueueFlareCascadeResult

/-! A compact 32-tick raw header for a three-phase program. The
three independent inputs are precisely Queue taps one, four and seven.
All eight upper words come from the same calibrated origin. -/
namespace Rule30.ForwardLoom.Switch.Cascade
open Rotor.Front.Pair.Compass.Queue (launch)
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Fast (Top Clock raw)

open Watched.Control.Motion.Vault (Ray.walk)
open Ruler (frame)
open Toggle (atSite)

def program : CTS.Program where
  size := 3
  positive := by decide
  rules i := if i.val=0 then [true,false,false] else if i.val=1 then [true] else []

def target : Plan.Target where
  prog := program
  mark := ⟨2,by decide⟩
  width := 3
  expands := by decide
  fits := by
    intro i
    change (if i.val=0 then [true,false,false] else if i.val=1 then [true] else []).length≤3
    split
    · decide
    split <;> decide

variable (w : Tape) (a b c : Bool)

def left := Probe.site0 w 7

theorem plate : Base (board w a b c) (left w) 124 := by
  intro i hi
  rw [board,Toggle.join,if_pos (by
    unfold Toggle.ray due;dsimp [left,Probe.site0,Probe.due] at hi;omega),
    Toggle.below _ _ (by unfold due;dsimp [left,Probe.site0,Probe.due] at hi;omega),Toggle.plain]
  apply same
  dsimp [left,Probe.site0,Probe.due,due]
  omega

theorem wall : Base (board w a b c) (left w-77) 47 := by
  intro i hi
  rw [plate _ _ _ _ _ (by omega)]
  apply same
  omega

theorem top : Top (board w a b c) (cut w) (bits a b c) := by
  intro i
  rw [higher _ _ _ _ _ (by omega),show (cut w+↑i-cut w).toNat=i by omega]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
private theorem checks :
    let y := bits a b c
    Ray.walk y 32>>>35=y>>>35 ∧ Ray.walk y 4096=y ^^^ 1 ∧
    Ray.walk (y>>>5) 512=(y>>>5) ^^^ 1 ∧
    Ray.walk (y>>>11) 64=(y>>>11) ^^^ 1 ∧
    (List.ofFn fun i : Fin (raw program).length =>
      (Ray.walk y 31).testBit (35+1+i.val))=raw program ∧
    y<2^40 ∧ y.testBit 11=(!a) ∧ y.testBit 5=(!b) ∧ y.testBit 0=(!c) := by
  cases a <;> cases b <;> cases c <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
private theorem initial :
    Ray.walk 0xf310e6c9ff (32*(launch 0 [a,b,c]%256))=bits a b c := by
  cases a <;> cases b <;> cases c <;> decide +kernel

def clock (e : Nat) : Clock where
  x := board w a b c
  d := cut w+35
  P := 32
  E := e
  H := (top w a b c).returns (checks a b c).1
  B j := (cut w+35-inspect (left w-77) (2^(5+j))).toNat
  L j := by
    have h := interior (left w-77) (2^(5+j))
    have ahead : left w≤cut w := by
      dsimp [left,Probe.site0,cut,atSite,site];omega
    rw [show 32*2^j=2^(5+j) from (Nat.pow_add 2 5 j).symm,
      show cut w+35-↑(cut w+35-inspect (left w-77) (2^(5+j))).toNat=
        inspect (left w-77) (2^(5+j)) by omega]
    exact (wall w a b c).changed _

variable (e : Nat)

set_option maxRecDepth 32768 in
theorem loaded : (clock w a b c e).Loaded program := by
  apply Eq.trans _ (checks a b c).2.2.2.2.1
  unfold Clock.table
  congr 1
  funext i
  rw [←(top w a b c).run 31 (35+1+i.val)]
  change frame _ 31 (cut w+35+1+↑i.val)=_
  congr 1
  omega

theorem taps :
    let q := clock w a b c e
    q.tap 1=cut w+11 ∧ q.tap 4=cut w+5 ∧ q.tap 7=cut w ∧
    q.x (q.tap 1)=(!a) ∧ q.x (q.tap 4)=(!b) ∧ q.x (q.tap 7)=(!c) := by
  let q := clock w a b c e
  have l : q.tap 1=cut w+11 := q.locate ((top w a b c).higher 11) 1 (checks a b c).2.2.2.1
  have m : q.tap 4=cut w+5 := q.locate ((top w a b c).higher 5) 4 (checks a b c).2.2.1
  have r : q.tap 7=cut w := q.locate (top w a b c) 7 (checks a b c).2.1
  dsimp only
  refine ⟨l,m,r,?_,?_,?_⟩
  · rw [l]
    exact ((top w a b c) 11).trans (checks a b c).2.2.2.2.2.2.1
  · rw [m]
    exact ((top w a b c) 5).trans (checks a b c).2.2.2.2.2.2.2.1
  rw [r]
  have h := ((top w a b c) 0).trans (checks a b c).2.2.2.2.2.2.2.2
  simpa only [Int.natCast_zero,Int.add_zero] using h

theorem blank (i : Int) (l : cut w+40≤i) : board w a b c i=false := by
  rw [higher _ _ _ _ _ (by omega)]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (checks a b c).2.2.2.2.2.1
    (Nat.pow_le_pow_right (by decide) (by omega)))

theorem origin (u : List Bool) :
    bits a b c=Ray.walk 0xf310e6c9ff (32*(launch 0 (a::b::c::u)%256)) := by
  rw [←initial a b c]
  simp [Rotor.Front.Pair.Compass.Queue.formula,Rotor.Front.Pair.Compass.Queue.body]
  congr 1 <;> omega

end Rule30.ForwardLoom.Switch.Cascade
