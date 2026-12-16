import Rule30.TrackQuorumSieve

/-! Calibrate the selected strobe dates for any requested phase.
Only a single moving site is sampled. The indicated dates must
all read zero. -/
namespace Rule30.TrackQuorum.Phase
open Rotor.Front.Pair.Compass.Queue (Panel)
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

def chosen (q : Panel) (k : Nat) := sieve q k (k+1) (List.range (cycle k))
def dates (q : Panel) (k r : Nat) :=
  (chosen q k).2.map fun i => (cycle k-r+(chosen q k).1+i)%cycle k

theorem calibrated (q : Panel) (k : Nat) :
    Good q k (k+1) (List.range (cycle k)) (chosen q k) :=
  sieved q k _ _ (by rw [List.length_range];exact positive k)
    (by rw [List.length_range];exact Nat.le_refl _) (fun _ l => List.mem_range.mp l)
    List.nodup_range

theorem selected (q : Panel) (k s : Nat) :
    quiet q k s (chosen q k).2 ↔ s%cycle k=(chosen q k).1 := by
  have a := (calibrated q k).2.2.2 (s%cycle k)
    (List.mem_range.mpr (Nat.mod_lt s (positive k)))
  rw [←a]
  exact forall_congr' (fun d => forall_congr' (fun _ => by rw [reduce q k s]))

theorem translated (m s r c : Nat) (a : r<m) (b : c<m) :
    (s+(m-r+c))%m=c ↔ s%m=r := by
  constructor
  · intro e
    have h := congrArg (fun x => (x+(m-c+r))%m) e
    dsimp only at h
    rw [Nat.mod_add_mod,show s+(m-r+c)+(m-c+r)=s+m+m by omega,
      Nat.add_mod_right,Nat.add_mod_right,show c+(m-c+r)=m+r by omega,
      Nat.add_mod_left,Nat.mod_eq_of_lt a] at h
    exact h
  intro e
  rw [←Nat.mod_add_mod,e,show r+(m-r+c)=m+c by omega,
    Nat.add_mod_left,Nat.mod_eq_of_lt b]

theorem size (q : Panel) (k r : Nat) :
    (dates q k r).length≤k+1 ∧ ∀d∈dates q k r,d<cycle k := by
  refine ⟨by rw [dates,List.length_map];exact (calibrated q k).2.1,?_⟩
  intro d h
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
  exact Nat.mod_lt _ (positive k)

theorem date (q : Panel) (k r s : Nat) (l : r<cycle k) :
    quiet q k s (dates q k r) ↔ s%cycle k=r := by
  rw [←translated _ _ _ _ l (List.mem_range.mp (calibrated q k).1),←selected q k]
  simp only [quiet,dates,List.forall_mem_map]
  apply forall_congr'
  intro d
  apply forall_congr'
  intro _
  rw [Nat.add_comm s,←reduce,Nat.add_comm _ s,←Nat.add_assoc]

end Rule30.TrackQuorum.Phase
