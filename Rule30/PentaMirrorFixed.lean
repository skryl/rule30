import Rule30.PentaMirrorPreload
import Rule30.PentaMirrorSource
import Rule30.PentaTollStationCoupled

namespace Rule30.Penta.Mirror
set_option Elab.async false
set_option maxRecDepth 4096
variable {D N k t n : Nat}
open Toll (plate sparse)
open Toll.Station (machine cable lifted uniform initialMask)
open Rule30.HiddenTile.Holly.Home (period)
variable (p : Two.CM.Table) (σ : Two.CM.State)

theorem sizes (R : Nat) (h : 2≤R) : Good (Pitch.width R) R := by
  unfold Pitch.width
  exact ⟨by omega,by omega,by omega⟩

theorem codeGood {Q : Type} (c : Pitch.Code Q) :
    Good (Toll.Station.Driver.commonLine c).D (Toll.Station.Driver.commonLine c).N :=
  sizes c.size c.large

theorem maskLimit {D n : Nat} (g : 0<D) {z : Bits}
    (e : ∀j,n≤j → z j=false) {i : Nat} (l : period*(D*n)≤i) :
    initialMask D z i=false := by
  cases v : initialMask D z i
  · rfl
  obtain ⟨j,rfl,b⟩ := (Toll.Station.initialMask_iff _ g _ _).mp v
  have u := Nat.le_of_mul_le_mul_left l (show 0<period by unfold period;decide)
  rw [e j (Nat.le_of_mul_le_mul_left u g)] at b
  contradiction

theorem pin (a : Toll.Station.Line) (g : Good a.D a.N) (X : Nat → Row) (t : Nat) :
    (lane a.D a.N (feed X) t).west 0=a.voltage X t := by
  apply Bool.eq_iff_iff.mpr
  rw [returned g,a.signal]
  simp only [due,span,Nat.mul_assoc,Nat.add_comm a.N,feed,send,period]

theorem preloadAt (a : Toll.Station.Line) (g : Good a.D a.N) (X : Nat → Row)
    (u : Bits) (t : Nat) :
    (loaded a.D a.N u (feed X) t).west 0=(a.voltage X t || u t) := by
  rw [output,pin a g]


end Rule30.Penta.Mirror
