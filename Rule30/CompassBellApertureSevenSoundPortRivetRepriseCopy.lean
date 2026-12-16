import Rule30.CompassBellApertureSevenSoundPortRivetRepriseCompact

/-! All three positive readings are actual marked one-head
launches. Both later symbols come from executing the same raw
copy instruction. A high at tick 98 also occurs on the low
installation, where it is an unqualified reading. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Reprise.Compact
open Fast (Clock Top)
open Watched.Control.Motion.Vault (Ray.walk)
open Flare.Focus

def program : CTS.Program := ⟨1,by decide,fun _=>[true]⟩
def target : Plan.Target := ⟨program,⟨0,by decide⟩,2,by decide,fun _=>by change 1≤2;decide⟩

def lowerAt (n : Nat) := 533*↑(n+1:Nat)-(205:Int)

variable (n : Nat) (b : Bool)

theorem west : Lower (board n b) (lowerAt n) 0 := by
  have a := (finite n b).1.west.west.west.west.west
  rw [show 533*↑(n+1:Nat)-(41:Int)-41-41-41-41=lowerAt n by unfold lowerAt;omega] at a
  exact a.phase (by decide)

def sender : Clock where
  x := board n b
  d := root n+24
  P := 2
  E := Queue.launch 0 [b]
  B := fun j=>witness (lowerAt n) (root n+24) (2^(1+j))
  H := (exposed n b).returns (k:=24) (by cases b <;> decide +kernel)
  L := by
    intro j
    have h := (west n b).changed (root n+24) (1+j)
    rw [Nat.pow_add] at h ⊢
    exact h

theorem loaded : (sender n b).Loaded program := by
  have p : (List.ofFn fun i : Fin (Fast.raw program).length =>
      (Ray.walk (raw b) 1).testBit (25+i.val))=Fast.raw program := by
    cases b <;> decide +kernel
  apply Eq.trans _ p
  unfold Clock.table
  apply congrArg List.ofFn
  funext i
  rw [←(exposed n b).run 1 (25+i.val)]
  change Ruler.frame (board n b) 1 (root n+24+1+↑i.val)=_
  apply congrArg (Ruler.frame (board n b) 1)
  omega

private theorem locate (r j : Nat)
    (p : Ray.walk (raw b >>> j) (2*2^r)=(raw b >>> j) ^^^ 1) :
    (sender n b).tap r=root n+↑j :=
  (sender n b).locate ((exposed n b).higher j) r p

set_option maxRecDepth 4000
set_option maxHeartbeats 800000

theorem taps :
    (sender n b).tap 1=root n+20 ∧ (sender n b).tap 4=root n+15 ∧
    (sender n b).tap 7=root n+↑(if b then 0 else 5 : Nat) := by
  refine ⟨locate n b 1 20 ?_,locate n b 4 15 ?_,locate n b 7 _ ?_⟩
  all_goals cases b <;> decide +kernel

theorem contacts :
    board n b (root n+20)=b ∧ run (board n b) 98 (root n+15+98)=true ∧
    run (board n b) 882 (root n+882)=b := by
  have g (t k : Nat) :
      run (board n b) t (root n+↑k+↑t)=(Ray.walk (raw b) t).testBit k :=
    (exposed n b).run t k
  have q := g 882 0
  rw [Int.natCast_zero,Int.add_zero] at q
  rw [show (882:Int)=↑(882:Nat) from rfl,q,show (98:Int)=↑(98:Nat) from rfl,show (15:Int)=↑(15:Nat) from rfl,g,show (20:Int)=↑(20:Nat) from rfl,exposed]
  cases b <;> decide +kernel

theorem repeats (i : Nat) : Path.state program [true] i=CTS.initial program [true] := by
  induction i with
  | zero => rfl
  | succ i h => rw [Path.successor,h];rfl

theorem elapsed (i : Nat) :
    Path.elapsed program [true] i=7*8^i-7 := by
  rw [Path.elapsed,repeats,formula,Nat.pow_mul]
  change 8^i*7-7=_
  rw [Nat.mul_comm]

theorem command (i : Nat) :
    let c := sender n true
    let m := 7*8^i-7
    c.parse (c.row m) (3*i) [true]=true ∧
      c.Mark 1 0 (c.row m) ∧
      ∃d,0<d ∧ (∀t,c.RawMove (Fast.shape program) (c.row m) t ↔ t=d) ∧
        m+d=7*8^(i+1)-7 := by
  have h : Path.live program [true] (i+1) := by
    intro k _
    rw [repeats]
    exact fun a=>nomatch a
  obtain ⟨_,p,d,v,q,r,_⟩ := Path.move (loaded n true)
    (show (sender n true).E=Queue.launch 0 [true] from rfl) h
  rw [elapsed,repeats] at p
  rw [elapsed] at q
  rw [elapsed,elapsed] at r
  exact ⟨p,⟨3*i,[],by omega,p⟩,d,v,q,r⟩

theorem drains :
    let c := sender n false
    (∀t,c.RawMove (Fast.shape program) c.x t ↔ t=3) ∧
      c.parse (c.row 3) 3 []=true ∧
      (∀t,¬c.RawMove (Fast.shape program) (c.row 3) t) := by
  let c := sender n false
  have e : c.E+3=Queue.launch 3 [] := rfl
  have f : c.E+0=Queue.launch 0 [false] := rfl
  have a := c.rawMove (loaded n false) f
  rw [c.zero] at a
  refine ⟨a,(c.parsed e ..).mpr ⟨rfl,rfl⟩,?_⟩
  rintro t ⟨j,b',w,g,_⟩
  have := ((c.parsed e ..).mp g).2
  contradiction

end Reprise.Compact

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
