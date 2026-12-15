import Rule30.WatchHeadCanalDirectAlarm
import Rule30.CompassQueueFastRaw

/-! The singleton input, both timers and both address-four
reads belong to the moving Queue. The raw three-bit tables
are 010 for the later original and 100 for the generated head. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Direct
open Kind
open Compass.Pulse (Word)
open Watched.Control.Motion.Vault (Ray.walk)

def tape (q : Kind) (b : Bool) : Word := match q with
  | prior => [true,b]
  | child => [b]
def prog (q : Kind) : CTS.Program :=
  ⟨2,by decide,fun i => if i.val=0 then [decide (q=child)] else [decide (q=prior),false]⟩
def goal (q : Kind) : Plan.Target :=
  ⟨prog q,⟨1,by change 1<2;decide⟩,2,by decide,by
    intro i
    change (if i.val=0 then [_] else [_,false]).length≤2
    split <;> simp⟩

def seed : Kind → Nat
  | prior => 0x646
  | child => 0x206

def topWord (q : Kind) (b : Bool) := fuel q b >>> (tap q-1)
def code (q : Kind) (n : Nat) := encode (fun _ => site n)
  (fun w => fuel q (w.getLast?.getD false))

variable (q : Kind) (n : Nat) (b : Bool)

theorem placed : (code q n).row (tape q b)=board q n b := by
  rw [code,encoded]
  cases q <;> rfl

theorem top : Fast.Top (board q n b) (site n+↑(tap q)) (topWord q b) := by
  have e : Fast.Top (board q n b) (site n+1) (fuel q b) := upper _ _ _
  have l : 1≤tap q := by cases q <;> decide
  rw [show site n+↑(tap q)=site n+1+↑(tap q-1:Nat) by omega]
  exact e.higher _

theorem orbit : Ray.walk (seed q) (2*launch 0 (tape q b))=topWord q b := by
  cases q <;> cases b <;> decide +kernel

def sender (q : Kind) (n : Nat) (b : Bool) : Fast.Clock where
  x := board q n b
  d := site n+↑(tap q)+8
  P := 2
  E := launch 0 (tape q b)
  B := fun j => witness (site n) (site n+↑(tap q)+8) (2^(1+j))
  H := Fast.Top.returns (k:=8) (top q n b)
    (by cases q <;> cases b <;> decide +kernel)
  L := by
    intro j
    have p := (lower (site n) 0 (fuel q b)).changed (site n+↑(tap q)+8) (1+j)
    rw [Nat.pow_add] at p ⊢
    exact p

theorem loaded : (sender q n b).Loaded (prog q) := by
  have r : (List.ofFn fun i : Fin (Fast.raw (prog q)).length =>
      (Ray.walk (topWord q b) 1).testBit (9+i.val))=Fast.raw (prog q) := by
    cases q <;> cases b <;> decide +kernel
  apply Eq.trans _ r
  unfold Fast.Clock.table
  congr 1
  funext i
  rw [←(top q n b).run 1 (9+i.val)]
  change Ruler.frame (board q n b) 1 (site n+↑(tap q)+8+1+↑i.val)=_
  congr 1
  omega

theorem focus :
    (sender q n b).tap 1=site n+↑(tap q)+5 ∧ (sender q n b).tap 4=site n+↑(tap q) := by
  constructor
  · apply (sender q n b).locate ((top q n b).higher 5)
    change Ray.walk _ (2*2^1)=_
    cases q <;> cases b <;> decide +kernel
  apply (sender q n b).locate (top q n b)
  change Ray.walk _ (2*2^4)=_
  cases q <;> cases b <;> decide +kernel

theorem sampled :
    let x := sender q n b
    x.row (time q/2) (x.tap 4)=(if q=prior then b else true) ∧
    run x.x (time q) (point q n)=(if q=prior then b else true) := by
  intro x
  have e : 2*(time q/2)=time q := by cases q <;> decide
  have p := (top q n b).run (time q) 0
  rw [Int.natCast_zero,Int.add_zero,Ruler.frame,←contact] at p
  have h := p.trans (show (Ray.walk (topWord q b) (time q)).testBit 0=
    (if q=prior then b else true) by cases q <;> cases b <;> decide +kernel)
  refine ⟨?_,h⟩
  rw [show x.tap 4=site n+↑(tap q) from (focus q n b).2,Fast.Clock.row,Ruler.frame,
    show x.P=2 from rfl,e,←contact]
  exact h

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Direct
