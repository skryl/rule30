import Rule30.HiddenTileIvyPair

/-! A dropped double write on the initial rise brings all
future packets onto the short trajectory, even though that
trajectory may have many older unconsumed symbols. -/
namespace Rule30.HiddenTile.Ivy.Count.Peak
open Literal (Mounted slots)
open Twig (state reset Strike)
open Fifo (table line)
open Willow (Slot older)

variable {x y : Row} {n k d j : Nat}

theorem onRise (a : k<n) : table (program n) k=[true,true] := by
  rw [double,phase,Nat.mod_eq_of_lt (by omega)]
  exact Or.inl a

theorem lost (a : k<n) (q : Nat) :
    updated (maps (program n)) 0 3 k q=
      if q<k then 3 else if q=k then 1 else state (maps (program n)) 0 2 q := by
  rcases Nat.lt_trichotomy q k with z|rfl|z
  · rw [updated,if_pos z,if_pos z,constantFull]
  · rw [updated,if_neg (by omega),if_pos rfl,if_neg (by omega),if_pos rfl,constantFull]
    rfl
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (show k+1≤q by omega)
  rw [updated.after,reset,Nat.zero_add,constantFull,if_neg (by omega),if_neg (by omega),
    Twig.state.add (maps (program n)) 2 0 (k+1) u,Nat.zero_add,
    smallState n (k+1),if_pos (by omega)]
  change state _ _ (maps (program n) k 1) _=_
  rw [maps.drop,onRise a,if_neg (by decide)]

theorem merge (g : Mounted x (maps (program n)) 3) (b : Mounted y (maps (program n)) 2)
    (a : k<n) (v : Strike d j) (u : Nat) :
    slots (veto x k d j) (k+1+u)=slots (run y) (k+1+u) := by
  rw [g.editedPacket (literalAlive g _) v,lost a,if_neg (by omega),if_neg (by omega),b.packet]

theorem waveform (g : Mounted x (maps (program n)) 3)
    (b : Mounted y (maps (program n)) 2) (a : k<n) (v : Strike d j) (t : Nat) :
    veto x k d j t 0≠run y t 0 ↔ t=period*k+24483 ∨ t=period*k+24517 := by
  rw [g.compareEdit b (literalAlive g k) v,lost a]
  rcases Nat.lt_trichotomy (t/period) k with l|l|l
  · rw [if_pos l,smallState,if_pos (by omega)]
    exact iff_of_false (hidden _) (by unfold period at *;omega)
  · rw [if_neg (by omega),if_pos l,smallState,if_pos (by omega)]
    simp [differs,show older 1=false by rfl,show older 2=true by rfl,
      show (1:Slot)≠0 by decide,show (2:Slot)≠0 by decide]
    unfold period at *
    omega
  rw [if_neg (by omega),if_neg (by omega)]
  exact iff_of_false (by simp [differs]) (by unfold period at *;omega)

theorem literalLoss (g : Mounted x (maps (program n)) 3) (a : k<n) (v : Strike d j)
    (t : Nat) :
    emptyAt (veto x k d j) 0 t ↔ ∃q,t=anchor q+65 ∧ 2*n+1≤q := by
  obtain ⟨e,z⟩ := installation (program n)
  have b : Loaded (e.row [true,true,true]) (program n) 3 := z _
  have y := afterWrite b v (onRise a) t
  have h : phase n k=k := Nat.mod_eq_of_lt (by omega)
  have u : k+wait n k=2*n+1 := by rw [wait,h,if_neg (by omega)];omega
  rw [u] at y
  simp only [emptyAt,g.changed b (literalAlive g k) v] at y ⊢
  exact y

end Rule30.HiddenTile.Ivy.Count.Peak
