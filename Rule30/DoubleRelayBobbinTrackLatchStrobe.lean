import Rule30.DoubleRelayBobbinTrackLatchSparse

/-! A comparison of moving Queue sample dates. The external command
reader never observes the indices of missing dates. The odd part of
each interval has two possible normalizations. Six low bits suffice
to select one when at least one positive command remains. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Strobe
open HiddenTile.Ivy.Fifo (Word line)
open ForwardLoom.Spur.Walker (follows)
open Rotor.Front.Pair.Compass
open TrackClock (strobes)
open Interval (oddPart)
set_option Elab.async false

def factor (w : Word) := if w.headD false then 2 else 8
def Match (d : Nat) (v : Word) := (factor v*oddPart d + Queue.body v+4)%2^60=0

variable {p : CTS.Program} {w : Word} {k t : Nat}

theorem offset (live : ∀i,line p w i≠[]) (j : Nat) :
    strobes p w j + (Queue.panel p).P*Queue.launch 0 w =
      (Queue.panel p).P*(2^(3*j)*(Queue.body (line p w j)+4)) := by
  rw [TrackClock.elapsed,TrackClock.starts,TrackClock.headSkip,←Nat.mul_add,←Nat.mul_add,
    Nat.add_comm _ (Queue.launch 0 w),←Nat.add_assoc,(follows p w j (live j)).1,
    Queue.formula,Nat.mul_comm 3 (2^(3*j)),←Nat.mul_add,Nat.add_assoc]

theorem difference (live : ∀i,line p w i≠[]) (k t : Nat) :
    strobes p w t-strobes p w k = (Queue.panel p).P*
      (2^(3*t)*(Queue.body (line p w t)+4)-2^(3*k)*(Queue.body (line p w k)+4)) := by
  rw [←Nat.add_sub_add_right _ ((Queue.panel p).P*Queue.launch 0 w) _,
      offset live,offset live,←Nat.mul_sub]

private theorem normalize (v : Word) (m a : Nat) :
    factor v * oddPart (2^a*(Missing.base false (v.headD false)+16*m)) =
      Missing.base false (v.headD false)+16*m := by
  unfold factor Missing.base
  cases v.headD false
  · change 8*oddPart (2^a*(24+16*m))=24+16*m
    rw [show 24+16*m=2^3*(3+2*m) by omega,←Nat.mul_assoc,←Nat.pow_add,
      Interval.normalized _ _ (by omega)]
  change 2*oddPart (2^a*(22+16*m))=22+16*m
  rw [show 22+16*m=2^1*(11+8*m) by omega,←Nat.mul_assoc,←Nat.pow_add,
    Interval.normalized _ _ (by omega)]

theorem gap (live : ∀i,line p w i≠[]) (l : k<t) (e : Nat) :
    factor (line p w k)*oddPart (2^e*(strobes p w t-strobes p w k))+
      Queue.body (line p w k)+4=2^(3*(t-k))*(Queue.body (line p w t)+4) := by
  obtain ⟨m,h⟩ := Missing.merged p w false k t l live
  change strobes p w t-strobes p w k =
    2^(Missing.rank p+3*k)*(Missing.base false ((line p w k).headD false)+16*m) at h
  have a := difference live k t
  rw [Missing.power,show 3*t=3*k+3*(t-k) by omega,Nat.pow_add,Nat.mul_assoc,←Nat.mul_sub,
    ←Nat.mul_assoc,←Nat.pow_add] at a
  have b := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) (h.symm.trans a)
  rw [h,←Nat.mul_assoc,←Nat.pow_add,normalize,b,Nat.add_assoc]
  apply Nat.sub_add_cancel
  apply Nat.le_of_lt
  apply Nat.lt_of_sub_pos
  rw [←b]
  simp [Missing.base]
  omega

def predicts (q : Nat) := q%64=35 ∨ q%64=43 ∨ q%64=59

theorem head (v : Word) (q : Nat) (live : 0<Shape.highs v)
    (e : (factor v*q+Queue.body v+4)%512=0) :
    predicts q ↔ v.headD false=true := by
  unfold predicts
  cases v with
  | nil => exact (Nat.lt_irrefl 0 live).elim
  | cons b v =>
    cases b with
    | true =>
      cases v with
      | nil => change (2*q+6+4)%512=0 at e;exact iff_of_true (by omega) rfl
      | cons c v =>
        have := Queue.twice v
        cases c <;> simp [factor,Queue.body,Bool.toNat] at e <;> exact iff_of_true (by omega) rfl
    | false =>
      apply iff_of_false _ (by simp)
      cases v with
      | nil => exact (Nat.lt_irrefl 0 live).elim
      | cons c v =>
        cases v with
        | nil =>
          cases c
          · exact (Nat.lt_irrefl 0 live).elim
          change (8*q+52+4)%512=0 at e
          omega
        | cons d v =>
          cases c <;> cases d <;> simp [factor,Queue.body,Bool.toNat] at e <;> omega

theorem same (u v : Word) (q : Nat) (hu : 0<Shape.highs u) (hv : 0<Shape.highs v)
    (a : (factor u*q+Queue.body u+4)%512=0) (b : (factor v*q+Queue.body v+4)%512=0) :
    factor u=factor v := by
  exact congrArg (fun z => if z then 2 else 8)
    (Bool.eq_iff_iff.mpr ((head u q hu a).symm.trans (head v q hv b)))

theorem decoded (live : ∀i,line p w i≠[]) (l : k+20≤t) (e : Nat) {v : Word}
    (s : v.length<20) (a : 0<Shape.highs (line p w k)) (b : 0<Shape.highs v) :
    Match (2^e*(strobes p w t-strobes p w k)) v ↔ line p w k=v := by
  let q := oddPart (2^e*(strobes p w t-strobes p w k))
  have g := gap live (show k<t by omega) e
  have d : (factor (line p w k)*q+Queue.body (line p w k)+4)%2^60=0 := by
    unfold q
    rw [g]
    exact Nat.mod_eq_zero_of_dvd
      (Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 2 (by omega)) _)
  constructor
  · intro h
    change (factor v*q+Queue.body v+4)%2^60=0 at h
    have x := same _ _ q a b (by omega) (by omega)
    rw [x] at d
    have f : Queue.body (line p w k)%2^60=Queue.body v%2^60 := by omega
    have c : 2^(3*v.length+3) ∣ 2^60 := Nat.pow_dvd_pow _ (by omega)
    apply Queue.Fast.tape
    rw [←Nat.mod_mod_of_dvd _ c,f,Nat.mod_mod_of_dvd _ c,
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Queue.bounded v)
        (Nat.pow_le_pow_right (by decide) (by omega)))]
  intro h
  rw [←h]
  exact d

end Rule30.DoubleRelay.Bobbin.Track.Latch.Strobe
