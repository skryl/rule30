import Rule30.TrackLyricWestProbeTapsHold

/-! While sampling the next block, the previous timer runs on
blank inputs. Its second pulse tags just the final arriving pair.
Both lines are reused with all their finite old contents. -/
namespace Rule30.TrackLyric.West.Probe.Sync.Relay.Grid.Ripple.Pipe
open Rotor.Front.Pair.Compass
set_option Elab.async false
set_option maxHeartbeats 1550000
set_option maxRecDepth 1650

variable {p : CTS.Program} {f g : Nat → Pair} {b v b' : Ferry.Chain}
  {d y : Line p} {N D T S W j : Nat}

theorem detached (y : Line p) (v : Ferry.Chain) (g : Nat → Pair) (D : Nat)
    (l : S≤j) :
    driver y v g D S (j+1)=spin (driver y v g D S j) blank false := by
  rw [driver,running,clip,clip,if_neg (by omega),if_neg (by omega)]

def accumulating (b' : Ferry.Chain) (f : Nat → Pair) (T W j : Nat) (r : Drive p) :=
  let z := Ferry.flow b' (feed f (T+W) W) W j
  if j=W then System.wait z (boot r.tiles) else .sample z r

theorem sampling (e : process b d f N (T+S)=.sample (Ferry.startAt b') (driver y v g D S S))
    (z : 0<W)
    (atEnd : ∀i,emit (driver y v g D S i) true=true ↔ i=S+W)
    (l : j≤W) :
    process b d f N (T+S+j)=accumulating b' f (T+S) W j (driver y v g D S (S+j)) := by
  induction j with
  | zero =>
    rw [Nat.add_zero,Nat.add_zero,e,accumulating,if_neg (by omega)]
    rfl
  | succ j ih =>
    have h : emit (driver y v g D S (S+j+1)) true=decide (j+1=W) := by
      apply Bool.eq_iff_iff.mpr
      rw [atEnd,decide_eq_true_eq];omega
    rw [←Nat.add_assoc (T+S) j 1,process,ih (by omega),accumulating,if_neg (by omega),
      tick,←detached y v g D (show S≤S+j by omega),h,accumulating,
      Ferry.flow,source,if_pos (show j<W from l),feed,Nat.add_sub_cancel,←Nat.add_assoc S j 1]
    simp only [decide_eq_true_eq]

theorem nextTag (e : process b d f N T=waiting v y g D S 0)
    (l : 0<S) (z : 0<W) (quiet : ∀i,test g D (D+i)=false)
    (atStart : ∀i,emit (driver y v g D S i) false=true ↔ i=S)
    (atEnd : ∀i,emit (driver y v g D S i) true=true ↔ i=S+W) :
    atTag b d f N (T+S+W) W := by
  have u := opened e l quiet atStart
  have a := sampling u z atEnd (Nat.le_refl W)
  rw [accumulating,if_pos rfl] at a
  exact ⟨_,_,a⟩

end Rule30.TrackLyric.West.Probe.Sync.Relay.Grid.Ripple.Pipe
