import Rule30.HiddenTileIvyShort

/-! Exact first empty time on the short input and after any
single lost double write on the long input. -/
namespace Rule30.HiddenTile.Ivy.Count.Peak
open Fifo (table line Ended)
open Twig (state Strike)
open Willow (Slot)

def wait (n k : Nat) :=
  if phase n k=2*n+1 then 2*n+2 else 2*n+1-phase n k

variable {x : Row} {n k d j : Nat}

theorem smallEnds (n : Nat) : Ended (program n) [true] (2*n+1) := by
  intro k
  rw [(profile n).exhausted]
  constructor
  · rintro ⟨r,l,e⟩
    rw [zero] at e
    have b : phase n r≤r := Nat.mod_le _ _
    omega
  intro b
  exact ⟨2*n+1,b,(zero _ _).mpr (Nat.mod_eq_of_lt (by omega))⟩

theorem distance (n k : Nat) :
    0<wait n k ∧ phase n (k+wait n k)=2*n+1 ∧
    ∀r,k<r → r<k+wait n k → phase n r≠2*n+1 := by
  have b := bound n k
  have e (u : Nat) : phase n (k+u)=(phase n k+u)%(2*n+2) :=
    (Nat.mod_add_mod k _ u).symm
  unfold wait
  split
  · rename_i a
    refine ⟨by omega,?_,?_⟩
    · rw [phase,Nat.add_mod_right]
      exact a
    intro r l z
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (show k+1≤r by omega)
    rw [Nat.add_assoc,e,a,show 2*n+1+(1+u)=u+(2*n+2) by omega,
      Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
    omega
  refine ⟨by omega,?_,?_⟩
  · rw [e,Nat.mod_eq_of_lt (by omega)]
    omega
  intro r l z
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (show k≤r by omega)
  rw [e,Nat.mod_eq_of_lt (by omega)]
  omega

theorem firstZero (n k q : Nat) :
    (∃r,k<r ∧ r≤q ∧ height n r=0) ↔ k+wait n k≤q := by
  obtain ⟨a,b,c⟩ := distance n k
  constructor
  · rintro ⟨r,z,u,e⟩
    rw [zero] at e
    exact Nat.le_trans (Nat.le_of_not_lt (fun j => c r z j e)) u
  intro e
  exact ⟨_,by omega,e,(zero _ _).mpr b⟩

theorem afterWrite (g : Loaded x (program n) 3) (v : Strike d j)
    (b : table (program n) k=[true,true]) (t : Nat) :
    emptyAt (veto x k d j) 0 t ↔ ∃q,t=anchor q+65 ∧ k+wait n k≤q := by
  simp only [g.erasure (profile n) v b t,firstZero]

theorem afterDeletion (g : Loaded x (program n) 3) (v : Strike d j)
    (b : table (program n) k=[]) (t : Nat) :
    ¬emptyAt (veto x k d j) 0 t := by
  rw [g.stops (profile n) v k]
  rintro ⟨u,_,e⟩
  obtain ⟨a,y⟩ := revisedTape (profile n) k u
  have z := (tape.empty a).mp (y.trans e)
  rw [updated.after,Twig.reset,constantFull,Nat.zero_add] at z
  change state (maps (program n)) (k+1) (maps (program n) k 1) u=0 at z
  rw [maps.drop,b,if_pos rfl,constantFull] at z
  exact (by decide : (3:Slot)≠0) z

end Rule30.HiddenTile.Ivy.Count.Peak
