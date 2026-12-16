import Rule30.DoubleRelayBobbinTrackPostFoldbackReturn
import Rule30.DoubleRelayBobbinTrackPostBugleFlightEdit

/-! The increasing flight distances can all use periods from one
dyadic chain. The period *words* may depend on the distance. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Foldback
open HiddenTile.Birch (Exterior)
open Seam (whole back scale)
set_option Elab.async false
set_option maxHeartbeats 950000
set_option maxRecDepth 1800

open Bugle
open Bugle.Flight (Launch)
open HiddenTile.Fir (view)

def Receiver (a p : Nat) := Exterior (Bugle.init steady false) a p

private theorem dimensions {z : Row} {m : Nat} (w : finite z m) :
    ∃a p,0<p ∧ a+p≤reserve m ∧ Exterior z a p := w

theorem recurring : ∃a p,0<p ∧ a+p≤reserve 138628 ∧ Receiver a p := by
  have q := finitePlan (p:=steady) (m:=0) (n:=1) (by decide) rfl false
  rw [steadyTime,Nat.mul_one] at q
  exact dimensions q

theorem phases {a p k : Nat} {x : Row} {i j : Bool} (q : Receiver a p)
    (l : 0<k) (w : Launch x k i j) : Exterior (run x (64360*k)) a p := by
  have e (r : Int) (g : r<0) :
      run x (64360*k) r=Bugle.init steady false r := by
    have f := (Flight.receipt w l).1 (r-160) (by omega)
    have u := (first steady false).1 (r-160) (by omega)
    rw [view,show (160:Int)+(r-160)=r by omega] at f u
    exact f.trans u.symm
  apply Seam.back
  intro r g
  rw [e _ (by omega),e _ (by omega)]
  exact whole q _ g

def lead (a p k : Nat) := base a (3*p) (64360*k)
def cycle (p k : Nat) := period (3*p) (64360*k)

theorem cost (a p k : Nat) :
    cycle p k=2^(32180*k)*(3*p) ∧ lead a p k=a+11*(cycle p k-3*p) := by
  rw [lead,base,cycle,period,show (64360*k+1)/2=32180*k by omega]
  exact ⟨rfl,rfl⟩

theorem chain (p k n : Nat) : cycle p (k+n)=2^(32180*n)*cycle p k := by
  rw [(cost 0 p _).1,(cost 0 p _).1,Nat.mul_add,Nat.add_comm (32180*k),Nat.pow_add,Nat.mul_assoc]

theorem allDistances :
    ∃a p,0<p ∧ a+p≤reserve 138628 ∧
      ∀k,0<k → ∀ x i j,Launch x k i j → Exterior x (lead a p k) (cycle p k) := by
  obtain ⟨a,p,l,u,q⟩ := recurring
  exact ⟨a,p,l,u,fun _ h _ _ _ w => compressed (phases q h w) l⟩

theorem installs :
    ∃a p,0<p ∧ a+p≤reserve 138628 ∧
      ∀k,0<k → ∃E : Encoding,E.left.bits.length=cycle p k ∧
        (∀w, E.row w=Flight.initial k (Flight.permit w) (Flight.value w)) ∧
        ∀w dense t,Flight.report dense (E.row w) t ↔
          (Flight.permit w && Flight.value w)=true ∧ ∃n,t=64360*k+138628*n+482 := by
  obtain ⟨a,p,l,u,h⟩ := allDistances
  refine ⟨a,p,l,u,?_⟩
  intro k r
  have q : 0<cycle p k := Nat.lt_of_lt_of_le (show 0<3*p by omega) (bigger _ _)
  have e : Exterior (Flight.initial k false false) (lead a p k) (cycle p k) :=
    h _ r _ _ _ (Flight.ready k false false _)
  refine ⟨Flight.encoding k _ _ q,?_,fun w => Flight.encoded q w e,?_⟩
  · simp [Flight.encoding]
  intro w dense t
  rw [Flight.encoded q w e]
  exact Flight.activation r _ _ _ _ _

end Rule30.DoubleRelay.Bobbin.Track.Post.Foldback
