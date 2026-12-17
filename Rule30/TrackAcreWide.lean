import Rule30.TrackAcreRecover

/-! Just two pairs of 223-cell neighborhoods cover every group
of every input. The first writes pass through a transient. All
later writes use a single phase of the periodic flank. -/
namespace Rule30.TrackAcre
open TrackRibbon (Group useful)
open Packet (Has evolve)
open Rule30.Two.Feedback.Five.Dwell (profile)
set_option Elab.async false
set_option maxHeartbeats 4000000

def panelBits (first a : Bool) :=
  if first then
    if a then 0x47f5aa3dad7a3905d83c956a456f57e92e513afb30ef56f52669eea2
    else 0x47f5aa3dad7a3905d83c956a456f57e92e513afb30ef56f52669eeaa
  else
    if a then 0x5cf0a88d1d2771334037d7731ceba5c4b6fd3f2ae2aef7b18ec99be6
    else 0x5cf0a88d1d2771334037d7731ceba5c4b6fd3f2ae2aef7b18ec99bea

private theorem west4 (p a : Bool) (j : Fin 4) :
    (panelBits p a).testBit j.val=(nibble (if p then 5 else 290) a).testBit j.val :=
  by decide +revert +kernel

private theorem phases (i : Nat) (j : Fin 223) :
    profile (origin (i+1)-3+j.val)=profile (origin 1-3+j.val) := by
  cases i with
  | zero => rfl
  | succ i =>
    have h := j.isLt
    unfold origin
    rw [index,index,profile,profile,if_pos (by omega),if_pos (by omega),
      Recurrent.ground,Recurrent.ground,if_pos (by omega),if_pos (by omega)]
    apply congrArg (Nat.testBit Recurrent.ring)
    apply congrArg Int.toNat
    omega

private theorem east219 (p a : Bool) (j : Fin 223) (l : 4≤j.val) :
    (panelBits p a).testBit j.val=profile (origin (if p then 0 else 1)-3+j.val) :=
  by decide +revert +kernel

theorem neighborhood (i : Nat) (a : Bool) (j : Nat) (h : j<223) :
    (panelBits (decide (i=0)) a).testBit j=sheet (5*index i) a (origin i-3+j) := by
  by_cases e : j<4
  · rw [west4 _ _ ⟨j,e⟩]
    simp only [decide_eq_true_eq]
    exact anchor i a j e
  have g := gap i
  rw [east_sheet _ _ _ (by unfold origin cutoff;omega) (by unfold origin;omega),
    east219 _ _ ⟨j,h⟩ (by dsimp;omega)]
  cases i with
  | zero => rfl
  | succ i => exact (phases i ⟨j,h⟩).symm

theorem panel_all (u v : List Group) (g : Group) (b : Bool) :
    let gs := u++g::v
    Has (run (install gs b) 274) (site (count gs.length) u.length-3) 223
      (panelBits (decide (u.length=0)) (useful g)) := by
  dsimp only
  intro j h
  have e := shelter u v g b (-3+↑j) (by omega) (by omega)
  dsimp only at e
  rw [neighborhood _ _ _ h]
  simpa only [Int.sub_eq_add_neg,Int.add_assoc] using e.symm

end Rule30.TrackAcre
