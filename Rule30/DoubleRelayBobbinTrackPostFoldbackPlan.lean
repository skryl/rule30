import Rule30.DoubleRelayBobbinTrackPostFoldbackReturn
import Rule30.DoubleRelayBobbinTrackPostBuglePeriod

/-! Any recurring order tail gives one choice of a,p for all
prefixes. The orders in the prefix and the physical gate bit may
vary independently. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Foldback
open HiddenTile.Birch (Exterior)
open Seam (whole back scale)
set_option Elab.async false
set_option maxHeartbeats 950000
set_option maxRecDepth 1800

open Bugle (Plan rest time init)

theorem program {d : Plan} {n : Nat} (l : 0<n) (e : rest d n=d) :
    ∃a p,0<p ∧ a+p≤reserve (time d n) ∧
      ∀c m,rest c m=d → ∀b,Exterior (init c b)
        (base a (3*p) (time c m)) (period (3*p) (time c m)) := by
  have h := Bugle.finitePlan (p:=d) (m:=0) l
    (show rest d 0=rest d n by rw [e];funext k;rw [rest,Nat.zero_add]) false
  obtain ⟨a,p,v,u,q⟩ := h
  refine ⟨a,p,v,u,?_⟩
  intro c m g b
  have j (i : Int) (s : i<0) : run (init c b) (time c m) i=init d false i := by
    have f := Bugle.sameWest d false 0 i (by omega)
    rw [Bugle.sameWest c b m _ (by omega),g]
    rw [show rest d 0=d by funext k;rw [rest,Nat.zero_add]] at f
    exact f.symm
  apply compressed _ v
  apply back
  intro i s
  rw [j _ (by omega),j _ (by omega)]
  exact whole q _ s

theorem plans {d : Plan} {n : Nat} (l : 0<n) (e : rest d n=d) :
    ∃a p,0<p ∧ a+p≤reserve (time d n) ∧
      ∀c m,rest c m=d → ∃E : Encoding,
        E.left.bits.length=period (3*p) (time c m) ∧
        E.left.bits.length+base a (3*p) (time c m)≤allowance (time c m) (time d n) ∧
        ∀w,E.row w=init c (w.headD false) := by
  obtain ⟨a,p,v,s,h⟩ := program l e
  refine ⟨a,p,v,s,?_⟩
  intro c m g
  have r : 0<period (3*p) (time c m) := Nat.lt_of_lt_of_le (show 0<3*p by omega) (bigger _ _)
  refine ⟨Bugle.encoding c _ _ r,?_,?_,fun w => Bugle.encoded r w (h c m g false)⟩
  · simp [Bugle.encoding]
  simp only [Bugle.encoding,List.length_ofFn]
  rw [Nat.add_comm]
  exact size s _

end Rule30.DoubleRelay.Bobbin.Track.Post.Foldback
