import Rule30.WatchHeadCanalLandingProgram
import Rule30.WatchHeadCanalLandingGenerated

/-! One finite installation per chosen address. A shared, sparse,
multi-visit comparison and a routed single low are different outputs.
The constructor still receives the selected launch date. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Landing
namespace Eight
open Compass.Pulse (Word)
open Pattern (zeros)
variable (P w : Word) (k n : Nat)

def fixed := occupancy (program P) (input w) k n

theorem alarm :
    let c := fixed P w k n
    let t := Unison.elapsed (program P) (input w) k
    c.Loaded (program P) ∧
    (Solo.Gate.heard c.x ↔ tape P w k=[]) ∧
    (Solo.Gate.heard c.x ↔ ¬∃d,c.RawMove (Fast.shape (program P)) (c.row t) d) ∧
    ∀i≤k, c.row (Unison.elapsed (program P) (input w) i) (c.tap (3*i+2))=false ↔
      tape P w i=[] :=
  ⟨(finite ..).1,verdict ..,noMove ..,fun _ l => contacts _ _ _ _ l⟩

theorem padding :
    ¬Solo.Gate.heard (fixed P0 [false] 32 n).x ∧
    Solo.Gate.heard (fixed P0 [false] 40 n).x := by
  rw [(alarm P0 [false] 32 n).2.1,(alarm P0 [false] 40 n).2.1,
    residual.2.2.1,residual.2.2.2.2]
  decide

def tester (v : Word) (a i : Nat) :=
  Pattern.device (program P) (input w) v a i (Pattern.rank a i+47)
    (Unison.elapsed (program P) (input w) (a+16*i)) n

theorem visits (v : Word) (l : v.length<16) (a i : Nat) :
    let c := tester P w n v a i
    c.Loaded (program P) ∧
    ∀r≤i, Pattern.test c (Unison.elapsed (program P) (input w) (a+16*r)) (Pattern.rank a r)
      ↔ tape P w (a+16*r)=v := by
  refine ⟨header ..,?_⟩
  intro r h
  exact Pattern.compare _ _ v a i _ _ _ h l (by unfold Pattern.rank;omega)

theorem terminal :
    Pattern.test (tester P0 [false] n (zeros 8) 0 2)
      (Unison.elapsed (program P0) (input [false]) 32) (Pattern.rank 0 2) :=
  ((visits P0 [false] n (zeros 8) (by decide) 0 2).2 2 (by decide)).mpr residual.2.2.1

theorem first {u : Word} (a i r : Nat) (b : r<14)
    (e : tape P w (a+16*i)=zeros r++u) :
    let h := Solo.Gate.heard (Pattern.port (program P) (input w) a i n r false).x
    let g := Solo.Gate.heard (Pattern.port (program P) (input w) a i n r true).x
    (h ↔ u.head?=some true) ∧ (¬h ∧ ¬g ↔ u.head?=some false) ∧ (¬h ∧ g ↔ u=[]) :=
  Pattern.scan _ _ _ _ _ (by omega) e

theorem preceding :
    ¬Solo.Gate.heard (Pattern.port (program P0) (input [false]) 0 2 n 8 false).x ∧
    Solo.Gate.heard (Pattern.port (program P0) (input [false]) 0 2 n 8 true).x := by
  have e : tape P0 [false] 32=zeros 8++[] := by rw [List.append_nil,residual.2.2.1]
  exact (first P0 [false] n 0 2 8 (by decide) e).2.2.mpr rfl

theorem daughter (b : Bool) :
    tape P [b] 2=zeros 6++(Y b++Z) ∧
    tape P [b] 2=zeros 8++(!b)::b::zeros 8 := by
  cases b <;> exact ⟨rfl,rfl⟩

def probe (b : Bool) := Pattern.port (program P) (input [b]) 2 0 n 8 false

theorem generated (b : Bool) :
    (probe P n b).Loaded (program P) ∧
    (Solo.Gate.heard (probe P n b).x ↔ b=false) ∧
    (probe P n b).tap 31+↑(ticks (program P) (Unison.elapsed (program P) (input [b]) 2))=
      Solo.Gate.port (ticks (program P) (Unison.elapsed (program P) (input [b]) 2)) n := by
  refine ⟨header ..,?_,placed ..⟩
  have h := (first P [b] n 2 0 8 (by decide) (daughter P b).2).1
  simpa only [probe,List.head?_cons,Option.some.injEq,Bool.not_eq_true'] using h

theorem duration (b : Bool) :
    ticks (program P) (Unison.elapsed (program P) (input [b]) 2)=
      2^(56+8*P.length)*
        (Queue.launch 6 (zeros 8++(!b)::b::zeros 8)-Queue.launch 0 (input [b])) := by
  rw [ticks,period,Unison.elapsed,Unison.date]
  change _ * (Queue.launch 6 (tape P [b] 2)-_)=_
  rw [(daughter P b).2]

end Eight
end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Landing
