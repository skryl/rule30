import Rule30.HiddenTileIvyEvent

/-! A single change at a writer or generated child, followed
by ordinary Rule 30 forever. The indicated turn is reported
as a miss. Future reports use the physically revised packet. -/
namespace Rule30.HiddenTile.Ivy
open Willow (Slot older newer)
open Twig (Map Feed Strike state reset)

def edit (x : Row) (k d j : Nat) :=
  Alder.change x (period*k+(15977+d)) (-15913+↑j)

def restart (x : Row) (k d j : Nat) := edit x k d j (period*(k+1))

def updated (f : Feed) (n : Nat) (i : Slot) (k u : Nat) :=
  if u<k then state f n i u else if u=k then Willow.pair false (newer (state f n i k))
  else state f (n+k+1) (reset f n i k) (u-(k+1))

variable {x : Row} {i : Slot} {f : Feed} {n k d j : Nat}

theorem edit.turn (x : Row) (k d j t : Nat) :
    edit x k d j (period*k+t)=Twig.change (orbit x k) d j t := by
  rw [edit,orbit,Twig.change,Alder.resume]

theorem edit.after (x : Row) (k d j t : Nat) (s : Strike d j) :
    edit x k d j (period*(k+1)+t)=run (restart x k d j) t := by
  have l : period*k+(15977+d)≤period*(k+1) := by
    unfold period
    rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
  exact Pine.afterEdit _ _ _ l _ _

theorem updated.after (f : Feed) (n : Nat) (i : Slot) (k m : Nat) :
    updated f n i k (k+1+m)=state f (n+k+1) (reset f n i k) m := by
  rw [updated,if_neg (by omega),if_neg (by omega),show k+1+m-(k+1)=m by omega]

theorem Aligned.index (g : Aligned x f n i) (a : marked x k) :
    state f n i k=Willow.pair true (newer (state f n i k)) := by
  rw [←(g.occupied k).mp a,Twig.pair.restore]

theorem Aligned.restart (g : Aligned x f n i) (a : marked x k) (s : Strike d j) :
    Aligned (Ivy.restart x k d j) f (n+k+1) (reset f n i k) := by
  have q := (g.after k).ready
  rw [g.index a] at q
  rw [Ivy.restart,Nat.mul_succ,edit.turn]
  exact q.edited s

theorem Aligned.revised (g : Aligned x f n i) (a : marked x k) (s : Strike d j) :
    Signals (edit x k d j) (updated f n i k) := by
  intro u t l
  rcases Nat.lt_trichotomy u k with b|rfl|b
  · have e : period*u+gate+t<period*k+(15977+d) := by
      unfold period gate
      unfold horizon at l
      omega
    rw [edit,Alder.change,if_pos e,updated,if_pos b]
    exact g.signals _ _ l
  · have q := (g.after u).ready
    rw [g.index a] at q
    rw [Nat.add_assoc,edit.turn,updated,if_neg (by omega),if_pos rfl]
    exact q.suppressed s t l
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (show k+1≤u by omega)
  rw [updated.after,Nat.mul_add,Nat.add_assoc,Nat.add_assoc,edit.after _ _ _ _ _ s,←Nat.add_assoc]
  exact (g.restart a s).signals _ _ l

end Rule30.HiddenTile.Ivy
