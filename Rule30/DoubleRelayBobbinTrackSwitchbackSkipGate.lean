import Rule30.DoubleRelayBobbinTrackSwitchbackSkipStock

/-! A low takes one entire additional, silent block. Each physical
answer sets the next site, announcement and duration. -/
namespace Rule30.TrackChime.Switchback.Fork.Skip
open TagRelay TagRelay.Apex
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Nibble Ready code)
open Routing.Op (LeftEq)
open Beacon.Long (test)
set_option Elab.async false
set_option maxHeartbeats 1500000
open ForwardLoom.B75.Diagonal (plate cut6 branch6 read6)
open Fir (view)
open Packet (Has)
open HiddenTile.Holly.Home.Sixteen (span)
open Beacon (Blank)
open Beacon.Long (Frame)
open ForwardLoom.B75.Diagonal (cut5 branch5 read5)
variable {x y : Row} {b : Bool} {i : Nibble} {n m : Nat}

def advance (j : Nat) (v : Bool) := if v then j+1 else j+2
def delay (w : Waits) (j : Nat) (v : Bool) :=
  if v then pre w j else duration w j+pre w (j+1)
def anchor (w : Waits) (j : Nat) (b v : Bool) := left b+27757+delay w j v
def interval (w : Waits) (j : Nat) (b v : Bool) := anchor w j b v+due v
def announced (w : Waits) (j : Nat) (b v : Bool) := anchor w j b v+Fork.start v

variable {w : Waits} {j : Nat} {v : Bool}

theorem carry (a : Ready x (wire w j) (saved v)) :
    Ready (run x (delay w j v)) (body (wire w (advance j v))) (saved v) ∧
      Clip x (delay w j v) (fun _=>False) := by
  obtain ⟨p,g⟩ := forward a (by cases v <;> unfold Inlet <;> decide)
  cases v with
  | true => exact ⟨p,g⟩
  | false =>
    obtain ⟨q,h⟩ := dormant p
    have u := g.append h
    rw [←run_add] at q
    obtain ⟨r,z⟩ := forward q (by unfold Inlet;decide)
    rw [←run_add] at r
    refine ⟨r,?_⟩
    apply (u.append z).rename
    intro _ _
    simp [glue]

theorem savedAt (a : Open w j x b) :
    Ready (run x (anchor w j b (x (site b))))
      (body (wire w (advance j (x (site b))))) (saved (x (site b))) := by
  rw [anchor,run_add]
  exact (carry (write a)).1

theorem again (a : Open w j x b) :
    Open w (advance j (x (site b))) (run x (interval w j b (x (site b)))) (x (site b)) := by
  rw [interval,run_add]
  exact openAt (savedAt a)

theorem margin (v : Bool) : due v+22122<124199 ∧
    Fork.start v+distance v+6743+4122≤due v := by decide +revert

theorem window (a : Open w j x b) (d : Bool) {t : Nat}
    (u : t<interval w j b (x (site b))+22122) :
    mark d x t ↔ t=announced w j b (x (site b)) ∨
      t=announced w j b (x (site b))+distance (x (site b)) := by
  have p := carry (write a)
  obtain ⟨r,q,_⟩ := round (savedAt a)
  have m := forward r (by cases sense (run x (anchor w j b (x (site b)))) (x (site b))
                          <;> unfold Inlet <;> decide)
  have h := (margin (x (site b))).1
  have z : Blank (run (run x (left b+27757)) (delay w j (x (site b)))) :=
    (frame (o:=.prepare) p.1).blank
  rw [announced]
  by_cases l : t<left b+27757
  · exact iff_of_false (quiet a d l p.2.1) (by unfold anchor;omega)
  by_cases e : t<anchor w j b (x (site b))
  · refine iff_of_false ?_ (by omega)
    unfold anchor at e
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt l)
    rw [mark,Beacon.Long.shift]
    exact fun g=>(p.2.2 z d i (by omega)).mp g
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt e)
  rw [mark,Beacon.Long.shift]
  unfold interval at u
  exact (q.2 m.2.1 d i (by omega)).trans (by
    cases x (site b) <;> simp [pair,Fork.start,distance] <;> omega)

theorem heard (a : Open w j x b) (d : Bool) {t : Nat} (l : t<interval w j b (x (site b)))
    (r : Bool) :
    Heard d x t r ↔ t=announced w j b (x (site b)) ∧ r=x (site b) := by
  have k : distance r≤22122 := by cases r <;> decide
  rw [Heard,window a d (by omega : t<_),window a d (by omega : t+distance r<_)]
  cases x (site b) <;> cases r <;> simp [distance] <;> omega

theorem chosen (a : Open w j x b) (v : Bool) :
    let y := edit x b v
    (∀k : Int,k≠site b → y k=x k) ∧
    Open w (advance j v) (run y (interval w j b v)) v ∧
    ∀d t r,t<interval w j b v →
      (Heard d y t r ↔ t=announced w j b v ∧ r=v) := by
  intro y
  have p : Open w j y b := fresh a (fun k l=>if_neg (by omega))
  have e : y (site b)=v := if_pos rfl
  rw [←e]
  exact ⟨fun _ u=>if_neg u,again p,fun d _ r l=>heard p d l r⟩

theorem separation (w : Waits) (j : Nat) (b : Bool) :
    interval w j b false=interval w j b true+(147220+66441*w (j+1)) := by
  unfold interval anchor
  rw [show delay w j false=duration w j+pre w (j+1) by rfl,show delay w j true=pre w j by rfl,
    show due false=95846 by rfl,show due true=95868 by rfl,duration]
  unfold pre
  omega

end Rule30.TrackChime.Switchback.Fork.Skip
