import Rule30.DoubleRelayBobbinTrackPostCueTandem

/-! A sliding four-sample test on one fixed column. The first
disagreement itself is masked by a high center. The next tick
has a low center and reveals the second disagreement. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Cue
open TrackChime
open TrackChime.Courier
open TagRelay TagRelay.Apex
open HiddenTile.Fir (view)
open HiddenTile.Holly.Home.Sixteen (Nibble)
open HiddenTile.Holly.Home.Sixteen renaming Ready → Armed
open Routing.Op (LeftEq)

set_option Elab.async false
set_option maxHeartbeats 700000
set_option maxRecDepth 1800

def start (k : Nat) := fly k+14521-128720
def First (x : Row) (t : Nat) := (∀s<t,quiet x s) ∧ ¬quiet x t

variable {x y : Row} {k t : Nat} {u b v : Bool}

theorem ending (l : 2≤k) : start k+128720=fly k+14521 := by
  unfold start fly;omega

theorem center (h : Coupled x y k v) (l : 2≤k) :
    run y (start k-1+64360) (-884)=true ∧ run y (start k+64360) (-884)=false := by
  have f := neighbor (waited h.mobile (by omega))
  rw [←run_add,←run_add] at f
  have a := shift h.mobile (t:=start k-1+64360)
    (by unfold start fly;omega) (j:= -885) (by decide)
  have c := shift h.mobile (t:=start k+64360)
    (by unfold start fly;omega) (j:= -885) (by decide)
  rw [show (-885:Int)+1= -884 by decide,
    show start k-1+64360+64360=fly k+14520 by unfold start fly;omega,f.1] at a
  rw [show (-885:Int)+1= -884 by decide,
    show start k+64360+64360=fly k+14521 by unfold start fly;omega,f.2] at c
  exact ⟨a.symm,c.symm⟩

theorem agreement (h : Coupled x y k v) (l : 2≤k) (r : t≤start k) :
    quiet x t ↔
    localRule (run y t (-884)) (run y (t+64360) (-884)) (run y (t+128720) (-884))=
    localRule (run y t (-884)) (run y (t+64360) (-884)) (run x (t+128720) (-884)) := by
  have b := (synchronized h).before
  have d := uniform h.mobile (t:=t) (by unfold start fly at *;omega)
  rw [quiet,b t (by unfold start fly at *;omega),
    b (t+64360) (by unfold start fly at *;omega),b (t+64361) (by unfold start fly at *;omega),d]

theorem silent (h : Coupled x y k v) (l : 2≤k) (r : t<start k) : quiet x t := by
  rw [agreement h l (by omega)]
  by_cases p : t+1=start k
  · rw [show t+64360=start k-1+64360 by omega,(center h l).1]
    simp [localRule]
  rw [(synchronized h).before (t+128720) (by have := ending l;omega)]

theorem signal (h : Coupled x y k v) (l : 2≤k) : ¬quiet x (start k) := by
  rw [agreement h l (Nat.le_refl _),(center h l).2,ending l]
  simp only [localRule,Bool.false_or,Bool.xor_right_inj]
  exact Ne.symm (switches h (by omega))

theorem first (g : Mask.Pin (Post.source x k) (Mask.control k) u b) (l : 2≤k) :
    First x (start k) :=
  ⟨fun _ p => silent (together g (by omega)) l p,signal (together g (by omega)) l⟩

theorem unique {s : Nat} (f : First x s) (g : First x t) : s=t := by
  rcases (show s<t ∨ t<s ∨ s=t by omega) with a|a|a
  · exact False.elim (f.2 (g.1 _ a))
  · exact False.elim (g.2 (f.1 _ a))
  exact a

end Rule30.DoubleRelay.Bobbin.Track.Post.Cue
