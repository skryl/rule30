import Rule30.BobbinRelayRailTwinStageTurnGatedParityReturnKey

/-!
Any common initial run of first-stage records supplies a physical first low.
After recovering the ancestor the same pulse train locates a second independent
linear combination of the two stage lengths.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def rate (k m : Nat) := 23*k+30*m
def pad (j : Nat) (c : Bool) :=
  15*(103+reserve (branch j))+(entry (branch j) c (mode j)).lag

variable {x y : Tape} {n N i j k m r v : Nat} {c : Bool}

theorem shallow (h : ∀z<n,x z=y z) (t : Nat) :
    ∀z<n,passes x t z=passes y t z := by
  induction t with
  | zero => exact h
  | succ t ih =>
    rw [passes,passes]
    exact same_prefix ih

theorem source (u : i≤N) (w : j≤N) (c : Bool) :
    ∀z<depth N i j,ancestor N i j c z=
      passes (Reread.source false true (pre N i j) (post N i j))
        (15*rate (pre N i j) (post N i j)+pad j c) z := by
  let y := Reread.source false true (pre N i j) (post N i j)
  let t := 15*(phase N i j+90)
  have e : ∀z<depth N i j,data N i j c z=passes y (t+28) z := by
    intro z l
    rw [data,Reread.tape,Double.prepare,Rec.concat,if_pos (by unfold depth at l;omega)]
  have g := through e 28
  rw [passes_add,cancel] at g
  have p := shallow g (age (rearCount j) (branch j) c)
  have f : t+age (rearCount j) (branch j) c=
      15*rate (pre N i j) (post N i j)+pad j c := by
    have q := (balance u w).2.2
    unfold t age pick pad rate mode
    unfold rearCount branch
    omega
  rw [←passes_add,f] at p
  exact p

theorem compose (k r : Nat) (s : Tape) :
    Stage.load (k+r) s=Stage.load k (Stage.load r s) := by
  unfold Stage.load
  induction k with
  | zero => rw [Nat.zero_add];rfl
  | succ k ih => rw [Nat.succ_add,Stage.copies,ih,Stage.copies]

theorem meter (l : v≤k) (m : Nat) (e : r≤132*v) :
    steps (Reread.source false true k m) (15*r) (Stage.ray v)=(r != 132*v) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le l
  have p : ∃s,Reread.source false true (v+t) m=Stage.frame false true (Stage.load v s) := by
    rw [Reread.source,Turn.initial,Turn.program,compose]
    exact ⟨_,rfl⟩
  obtain ⟨s,h⟩ := p
  have z := forward_sample (Stage.front_count (Stage.execute false true v s).1.forward) e
  rw [run_eq] at z
  rw [h,z]

theorem clock (u : i≤N) (w : j≤N) (c : Bool) (l : v≤pre N i j) (e : r≤132*v) :
    steps (ancestor N i j c) (15*rate (pre N i j) (post N i j)+pad j c+15*r)
        (Stage.ray v)=(r != 132*v) := by
  have p : Stage.ray v<depth N i j := by
    unfold depth Reread.depthAt Turn.last Stage.ray
    omega
  rw [through (source u w c) _ _ p,steps_add,RingScan.cancel]
  exact meter l _ e

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery
