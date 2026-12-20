import Rule30.LampStopBorrowBellEighteenGuard
import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatGuardImpact

/-!
A single-site intervention on the eastern computation leaves
the detector quiet before the shared checkpoint. The edited row
at that checkpoint already has the right residual preparation,
so no intervention is needed on the receiver.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Chime
open Zero (Pending)
open Ruler (frame)
open Bank (Mark)
open Rule30.LampStop.Borrow.Bell
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 5600

def prepared (x : Row) (j : Int) (T : Nat) := lane x (receiver (edge j T)) j T

variable {x y : Row} {z j : Int} {u T L t n k m s : Nat} {b v d : Bool}

theorem agreement (x : Row) (j : Int) (T : Nat) : Agree (prepared x j T) x j := by
  intro i l
  rw [prepared,lane,Port.mount,Drive.board,if_neg (by unfold Guard.west;omega),line,if_neg (by omega)]

theorem quietTrial (h : Pending x j (T+wait n v) true) (a : 12∣T)
    (l : u+t<date T) (q : j+2*↑t≤z+6) (d : Bool) :
    ¬Fires (Rule30.run (trial (entry x j T) u (pin z u (offset j T)) d) t) := by
  intro p
  let f := prepared x j T
  apply before h a l
  intro i g
  have w := p.2 i g
  change mark.testBit i=Rule30.run
    (trial (view f (offset j T)) u (pin z u (offset j T)) d) t (-36+↑i) at w
  rw [branch,view] at w
  have r := lower f (show u≤u+t by omega) z d (j:=j) (by rwa [Nat.add_sub_cancel_left])
  have a1 : offset j T≤j := by unfold offset edge Guard.west date nominal length;omega
  rw [r _ (by omega),show offset j T-↑(u+t:Nat)+(-36+↑i)=
    pos (edge j T) (nominal T) (u+t)+↑i by unfold offset pos date;omega] at w
  exact w

theorem resume (e : Cut T s k) (h : Pending x j (T+wait n v) true) (a : 12∣T)
    (r : Below y (frame (prepared x j T) s) j)
    (p : Pending y j (T-s+wait m b) true) (t : Nat) :
    Fires (Rule30.run (view y (offset j T-↑s)) t) ↔
      (∃i : Nat,s+t=date T+21+18*i) ∧ m=0 ∧ b=false := by
  have l := e.aligned
  have g := (through p (by unfold wait;omega) e.size).2
  rw [show T-s+wait m b+216*k=T-s+216*k+wait m b by omega] at g
  have u := alarm g (by omega) t
  obtain ⟨q,_,a0,w⟩ := e.same j
  let V := T-s+216*k
  change Fires (Rule30.run (view (lane (line y j (length T)) (receiver (edge (Guard.west j k) V))
      (Guard.west j k) V) (offset (Guard.west j k) V)) t) ↔
    (∃i : Nat,t=date V+21+18*i) ∧ m=0 ∧ b=false at u
  unfold V at u
  unfold prepared at r
  rw [q,w,a0,e.agree h a r] at u
  rw [u]
  have a1 : s≤date T := by have := e.early;unfold date nominal;omega
  have eq (i : Nat) : s+(date T-s+21+18*i)=date T+21+18*i := by
    rw [←Nat.add_assoc,←Nat.add_assoc,Nat.add_sub_of_le a1]
  constructor
  · rintro ⟨⟨i,e⟩,r⟩
    exact ⟨⟨i,e ▸ eq i⟩,r⟩
  rintro ⟨⟨i,e⟩,r⟩
  exact ⟨⟨i,Nat.add_left_cancel (e.trans (eq i).symm)⟩,r⟩

theorem reroute (e : Cut T s k) (h : Pending x j (T+wait n v) true) (a : 12∣T)
    (g : u≤s) (r : j+2*↑(s-u:Nat)≤z+6)
    (p : Pending (changed x u z d s) j (T-s+wait m b) true) (t : Nat) :
    Fires (Rule30.run (trial (entry x j T) u (pin z u (offset j T)) d) t) ↔
      (∃i : Nat,u+t=date T+21+18*i) ∧ m=0 ∧ b=false := by
  let f := prepared x j T
  have l : s≤date T := by have := e.early;unfold date nominal;omega
  by_cases q : u+t<s
  · constructor
    · exact fun v=>False.elim (quietTrial h a (by omega) (by omega) d v)
    rintro ⟨⟨i,p'⟩,_⟩
    omega
  have c : Pending (changed f u z d s) j (T-s+wait m b) true := by
    apply p.east
    intro i v
    by_cases t : j≤i
    · exact same (agreement x j T) u z d s _ t
    rw [lower f g z d r _ (by omega),lower x g z d r _ (by omega)]
    have z0 : Agree f x (j-24) := by
      intro i l
      by_cases o : j≤i
      · exact agreement x j T _ o
      unfold f
      rw [prepared,lane,Port.mount,Drive.board,if_neg (by unfold Guard.west;omega)]
      have m0 := head (literal x j (length T))
      have m1 : Border x j := by simpa [Ruler.origin] using h.1 0 (by omega)
      have w := (m0 (i-(j-24)).toNat (by omega)).symm.trans (m1 _ (by omega))
      rwa [show j-24+↑(i-(j-24)).toNat=i by omega] at w
    exact z0.front s _ v
  obtain ⟨w,hw⟩ := Nat.exists_eq_add_of_le (show s-u≤t by omega)
  subst t
  change Fires (Rule30.run (trial (view f (offset j T)) u (pin z u (offset j T)) d) _) ↔ _
  rw [run_add,branch,Nat.add_sub_of_le g,show u+(s-u+w)=s+w by omega]
  exact resume e h a (lower f g z d r) c w

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Chime
