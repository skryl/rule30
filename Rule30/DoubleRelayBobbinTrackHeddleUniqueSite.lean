import Rule30.DoubleRelayBobbinTrackHeddle
import Rule30.HiddenTileFirCore

/-! No spacetime orbit can support two full Heddle entrances at
different sites. At a fixed site, the returns have exactly period
eleven. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Heddle.Unique
open Rotor.Front.Pair.Compass.Queue.Flare (Base bit same)
open HiddenTile.Fir (view view_run)
set_option Elab.async false
set_option maxHeartbeats 850000
set_option maxRecDepth 1900

def At (x : Row) (t : Nat) (j : Int) := Ready (view (run x t) j)

variable {x : Row} {t u : Nat} {i j : Int}

theorem remains (h : At x t i) (s : Nat) :
    On (view (run x (t+s)) i) (s%11) := by
  rw [run_add,←view_run]
  exact Ready.always h s

theorem recurring (h : At x t i) (n : Nat) : At x (t+11*n) i := by
  rw [At,run_add,←view_run]
  exact Ready.returning h n

theorem signal (h : At x t i) (s : Nat) (e : s%11=2) :
    run x (t+s) (i-3)≠run x (t+s) (i-146) := by
  have r := remains h s
  rw [e] at r
  have l := r.fixed
  have k := congrArg (fun v : Nat => v.testBit 0) l
  change (Center.Reverse.word _ _ _).testBit 0=(pad 2).testBit 0 at k
  rw [Center.word_bit _ _ (by decide),Int.natCast_zero,Int.add_zero,view,
    show (i+ -3)=i-3 by omega] at k
  have b := r.base (-146) (by decide)
  rw [view,show i+ -146=i-146 by omega] at b
  rw [k,b]
  decide

theorem silent (h : At x t j) (s : Nat) (l : i<j) :
    run x (t+s) (i-3)=run x (t+s) (i-146) := by
  have r := remains h s
  have m := r.base (i-3-j) (by omega)
  have n := r.base (i-146-j) (by omega)
  rw [view,show j+(i-3-j)=i-3 by omega] at m
  rw [view,show j+(i-146-j)=i-146 by omega] at n
  rw [m,n]
  exact same (by omega)

theorem leftmost (h : At x t i) (g : At x u j) : j≤i := by
  apply Int.le_of_not_gt
  intro l
  have m := signal h (11*u+2) (by omega)
  have n := silent g (t+10*u+2) (i:=i) (by omega)
  rw [show u+(t+10*u+2)=t+(11*u+2) by omega] at n
  exact m n

theorem site (h : At x t i) (g : At x u j) : i=j :=
  Int.le_antisymm (leftmost g h) (leftmost h g)

theorem aligned (h : At x t i) (g : At x u i) (l : t≤u) : (u-t)%11=0 := by
  have a := (remains h (u-t)).fixed
  have b := (remains h (u-t+1)).fixed
  rw [show t+(u-t)=u by omega,g.2.1] at a
  rw [show t+(u-t+1)=u+1 by omega,(remains g 1).fixed] at b
  have table : ∀ r : Fin 11,1=pad r.val → pad (1%11)=pad ((r.val+1)%11) → r.val=0 :=
    by decide +kernel
  exact table ⟨(u-t)%11,by omega⟩ a (by dsimp;rw [show ((u-t)%11+1)%11=(u-t+1)%11 by omega];exact b)

theorem visits (h : At x t i) (l : t≤u) :
    At x u j ↔ i=j ∧ ∃n,u=t+11*n := by
  constructor
  · intro g
    have s := site h g
    subst j
    have := aligned h g l
    exact ⟨rfl,(u-t)/11,by omega⟩
  rintro ⟨rfl,n,rfl⟩
  exact recurring h n

end Rule30.DoubleRelay.Bobbin.Track.Heddle.Unique
