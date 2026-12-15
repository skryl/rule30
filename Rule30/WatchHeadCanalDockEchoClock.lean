import Rule30.WatchHeadCanalDockEchoBoard

/-! The unchanged top carries a genuine two-cell raw header, 10.
The common strip is a finite patch between fixed periodic tails. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Dock.Echo
open Compass.Pulse (Word)
open Fast (Clock Top)
open Ruler (frame)
open Watched.Control.Motion.Vault (Ray.walk)

def prog : CTS.Program := ⟨2,by decide,fun i => if i.val=0 then [true,false] else []⟩
def goal : Plan.Target := ⟨prog,⟨1,by decide⟩,2,by decide,by
  intro i
  change (if i.val=0 then [true,false] else ([] : Word)).length≤2
  split <;> decide⟩
def source (w : Word) := CTS.initial prog w
def marked (w : Word) := Halts CTS.next goal.marked (source w)

variable (s : Deck) (m : Nat) (w : Word)

def build : Frame s (tick m) where
  row := strip s m w
  even := even m
  west i hi := unchanged _ (by intro j _ _ _;unfold atPin at *;omega)
  east i hi := unchanged _ (by intro j _ _ _;unfold atPin at *;omega)

def west := bottom s (tick m)+↑(tick m)-↑(tick w.length)
def root : Int := 9-↑(tick w.length)

theorem lower : Lower (board s m w) (west s m w) 0 := by
  intro i
  rw [board,west,show bottom s (tick m)+↑(tick m)-↑(tick w.length)-↑i+
    ↑(tick w.length)-↑(tick m)=bottom s (tick m)-↑i by omega]
  exact (build s m w).lower _

theorem top : Top (board s m w) (7-↑(tick w.length)) 11 := by
  intro i
  rw [board,show (7:Int)-↑(tick w.length)+↑i+↑(tick w.length)-↑(tick m)=7-↑(tick m)+↑i by omega]
  exact (build s m w).top _

def sender : Clock where
  x := board s m w
  d := root w
  P := 2
  E := launch 0 w
  B := fun j => witness (west s m w) (root w) (2^(1+j))
  H := by
    intro i h
    exact (top s m w).returns (k:=0) (P:=2) (by decide +kernel) i
      (by unfold root at h;omega)
  L := by
    intro j
    have h := (lower s m w).changed (root w) (1+j)
    rw [Nat.pow_add] at h ⊢
    exact h

theorem loaded : (sender s m w).Loaded prog := by
  have p : (List.ofFn fun i : Fin (Fast.raw prog).length =>
      (Ray.walk 11 1).testBit (3+i.val))=Fast.raw prog := by decide +kernel
  apply Eq.trans _ p
  unfold Clock.table
  apply congrArg List.ofFn
  funext i
  rw [←(top s m w).run 1 (3+i.val)]
  change frame (board s m w) 1 (root w+1+↑i.val)=_
  apply congrArg (frame (board s m w) 1)
  unfold root
  omega

theorem observed : marked w ↔ ∃ i, (sender s m w).RawReport (Fast.shape prog) 1 i 0 :=
  (sender s m w).rawObserver (p:=goal) (w:=w) (loaded s m w) rfl

def copy := encode (s:=s) (fun _ => tick m) (build s m)
def code : Encoding := { copy s m with start := fun v => (copy s m).start v+↑(tick m)-↑(tick v.length) }

theorem placed : (code s m).row w=board s m w := by
  have e : (copy s m).row w=strip s m w := Dock.placed _ _ _
  funext i
  rw [board,←e,Encoding.row,Encoding.row]
  simp only [code,show (i<(copy s m).start w+↑(tick m)-↑(tick w.length)) ↔
    (i+↑(tick w.length)-↑(tick m)<(copy s m).start w) by omega,
    show (copy s m).start w+↑(tick m)-↑(tick w.length)-i-1=
      (copy s m).start w-(i+↑(tick w.length)-↑(tick m))-1 by omega,
    show i-((copy s m).start w+↑(tick m)-↑(tick w.length))=
      i+↑(tick w.length)-↑(tick m)-(copy s m).start w by omega]

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Dock.Echo
