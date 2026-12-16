import Rule30.DoubleRelayBobbinTrackPostFoldbackThirdBound
import Rule30.DoubleRelayBobbinTrackPostFoldbackFlight
import Rule30.DoubleRelayBobbinTrackPostFoldbackPlan

/-! Bound the cost of a nonrecurring prefix to any return.
The same pair of constants works for all positive flight distances. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Foldback.Third
open HiddenTile.Birch (Exterior)
open Seam (whole back scale)
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 1800

open Bugle (Plan rest time init)
open Bugle.Flight (Launch)

def allowance (u v : Nat) := 408*(2^((u+2)/3)*reserve v)

theorem size {a p v : Nat} (s : a+p≤reserve v) (u : Nat) :
    base a (24*p) u + period (24*p) u ≤ allowance u v := by
  have z := Nat.mul_le_mul_left (2^((u+2)/3)) s
  have y := bigger a u
  rw [Nat.left_distrib] at z
  unfold base allowance period at *
  rw [Nat.mul_left_comm (2^((u+2)/3)) 24 p]
  omega

theorem budget {x : Row} {u v d : Nat} (l : 0<v) (h : d≤1)
    (e : ∀j : Int,j<0 → run x (u+v) (j-↑d)=run x u j) :
    ∃a p,0<p ∧ a+p≤allowance u v ∧ Exterior x a p := by
  have s := returning (z:=run x u) (u:=0) l h (by
    intro j r
    rw [Nat.zero_add,←run_add]
    exact e j r)
  rw [Nat.zero_add] at s
  obtain ⟨a,p,w,z,g⟩ := s
  exact ⟨_,_,Nat.lt_of_lt_of_le (show 0<24*p by omega) (bigger _ _),
    size (v:=v) z u,compressed g w⟩

theorem program {d : Plan} {n : Nat} (l : 0<n) (e : rest d n=d) :
    ∃a p,0<p ∧ a+p≤reserve (time d n) ∧
      ∀c m,rest c m=d → ∀b,Exterior (init c b)
        (base a (24*p) (time c m)) (period (24*p) (time c m)) := by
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

def lead (a p k : Nat) := base a (24*p) (64360*k)
def cycle (p k : Nat) := period (24*p) (64360*k)

theorem cost (a p k : Nat) :
    cycle p k=2^((64360*k+2)/3)*(24*p) ∧ lead a p k=a+16*(cycle p k-24*p) :=
  ⟨rfl,rfl⟩

theorem chain (p k n : Nat) : cycle p k∣cycle p (k+n) := by
  have d : 2^((64360*k+2)/3)∣2^((64360*(k+n)+2)/3) := Nat.pow_dvd_pow _ (by omega)
  exact Nat.mul_dvd_mul d (Nat.dvd_refl _)

theorem allDistances :
    ∃a p,0<p ∧ a+p≤reserve 138628 ∧
      ∀k,0<k → ∀ x i j,Launch x k i j → Exterior x (lead a p k) (cycle p k) := by
  obtain ⟨a,p,l,u,q⟩ := recurring
  exact ⟨a,p,l,u,fun _ h _ _ _ w => compressed (phases q h w) l⟩

theorem installs :
    ∃a p,0<p ∧ a+p≤reserve 138628 ∧
      ∀k,0<k → ∃E : Encoding,E.left.bits.length=cycle p k ∧
        (∀w, E.row w=Bugle.Flight.initial k (Bugle.Flight.permit w) (Bugle.Flight.value w)) ∧
        ∀w dense t,Bugle.Flight.report dense (E.row w) t ↔
          (Bugle.Flight.permit w && Bugle.Flight.value w)=true ∧ ∃n,t=64360*k+138628*n+482 := by
  obtain ⟨a,p,l,u,h⟩ := allDistances
  refine ⟨a,p,l,u,?_⟩
  intro k r
  have q : 0<cycle p k := Nat.lt_of_lt_of_le (show 0<24*p by omega) (bigger _ _)
  have e : Exterior (Bugle.Flight.initial k false false) (lead a p k) (cycle p k) :=
    h _ r _ _ _ (Bugle.Flight.ready k false false _)
  refine ⟨Bugle.Flight.encoding k _ _ q,?_,fun w => Bugle.Flight.encoded q w e,?_⟩
  · simp [Bugle.Flight.encoding]
  intro w dense t
  rw [Bugle.Flight.encoded q w e]
  exact Bugle.Flight.activation r _ _ _ _ _

end Rule30.DoubleRelay.Bobbin.Track.Post.Foldback.Third
