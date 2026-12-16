import Rule30.TrackLyricWestEmptyCM

/-! The command restriction for the single-cell observer admits a weaker
form. Exclude only the strict interiors of transitions with a nonempty
write. Every intervening tick of a zero-head or empty-write command is
safe. A guard that implements this exclusion is still external. -/
namespace Rule30.TrackLyric.West.Empty
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
set_option Elab.async false
set_option maxHeartbeats 850000
set_option maxRecDepth 900

def tailAt (p : CTS.Program) (w : Word) (k : Nat) := k+(line p w k).length
def writing (p : CTS.Program) (w : Word) (k : Nat) := tailAt p w k<tailAt p w (k+1)
def insideWrite (p : CTS.Program) (w : Word) (t : Nat) :=
  ∃k s u,opening p w k s ∧ opening p w (k+1) u ∧ s<t ∧ t<u ∧ writing p w k

variable {p : CTS.Program} {w : Word} {k s t u n : Nat}

theorem sorted (a : opening p w k s) (b : opening p w n u) (d : k≤n) : s≤u := by
  unfold opening at a b
  induction b with
  | start =>
    obtain rfl : k=0 := by omega
    exact Nat.le_of_eq (a.unique .start)
  | @next n t _ b r ih =>
    by_cases l : k≤n
    · exact Nat.le_trans (ih l) (Nat.le_add_right ..)
    obtain rfl : k=n+1 := by omega
    exact Nat.le_of_eq (a.unique (.next b r))

theorem regular (o : opening p w k t) : ¬insideWrite p w t := by
  rintro ⟨j,s,u,a,b,c,d,_⟩
  rcases Nat.lt_or_ge j k with h|h
  · exact Nat.not_lt_of_le (sorted b o h) d
  exact Nat.not_lt_of_le (sorted o a h) c

theorem enclosed (h : ¬Halts CTS.next CTS.halted (CTS.initial p w)) (t : Nat) :
    ∃k s u,opening p w k s ∧ opening p w (k+1) u ∧ s≤t ∧ t<u := by
  have bound (n : Nat) (r : ∃s,opening p w n s ∧ t<s) :
      ∃k s u,opening p w k s ∧ opening p w (k+1) u ∧ s≤t ∧ t<u := by
    induction n with
    | zero =>
      obtain ⟨s,o,d⟩ := r
      have e : s=0 := Contact.Open.unique o .start
      omega
    | succ n ih =>
      obtain ⟨u,b,d⟩ := r
      obtain ⟨s,a⟩ := Contact.opens (p:=p) (w:=w) (n:=n) (fun v => h ⟨n,v⟩)
      rcases Nat.lt_or_ge t s with y|y
      · exact ih ⟨s,a,y⟩
      exact ⟨n,s,u,a,b,y,d⟩
  obtain ⟨s,a⟩ := Contact.opens (p:=p) (w:=w) (n:=t+1) (fun v => h ⟨t+1,v⟩)
  exact bound (t+1) ⟨s,a,a.long⟩

theorem increasing {x y : Nat} (e : 3<x) (l : x≤y) : width x≤width y := by
  have h : x.log2≤y.log2 :=
    (Nat.le_log2 (by omega : y≠0)).mpr
      (Nat.le_trans ((Nat.le_log2 (by omega : x≠0)).mp (Nat.le_refl _)) l)
  unfold width
  omega

theorem limit (o : opening p w k t) :
    Queue.stamp p w+t≤edgeAge p (tailAt p w k) := by
  have e := (Queue.range (3*k) (line p w k)).2
  rw [Queue.limit,←Nat.mul_add,Nat.pow_mul,show (2:Nat)^3=8 by decide,launch] at e
  rw [(measured o).1,edgeAge]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ e) _

theorem divOrder {x y z : Nat} (d : x≤y) : x/z≤y/z := by
  by_cases h : 0<z
  · exact (Nat.le_div_iff_mul_le h).mpr (Nat.le_trans (Nat.div_mul_le_self _ _) d)
  rw [show z=0 by omega]
  simp

theorem threshold (l : liveStart w) (a : opening p w k s)
    (m : expanded p w k) (d : s≤t)
    (h : observe p ((Queue.code p).row w) t=true) :
    edgeAge p (tailAt p w k)≤Queue.stamp p w+t := by
  have nz : w≠[] := by obtain ⟨v,rfl|rfl⟩ := l <;> simp
  obtain ⟨r,z⟩ := address m nz (measured a).2
  have q := increasing r (divOrder d)
  rw [z] at q
  exact Nat.le_trans (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0<8) q)) _) (passed h).2

theorem confined (g : produces p) (l : liveStart w) (a : opening p w k s)
    (b : opening p w (k+1) u) (d : s≤t) (e : t<u)
    (h : observe p ((Queue.code p).row w) t=true) : writing p w k := by
  apply Classical.byContradiction
  intro r
  have y : tailAt p w (k+1)≤tailAt p w k := Nat.le_of_not_gt r
  rcases initial g l b with ⟨v,_⟩|v
  · have := Nat.le_trans (divOrder (Nat.le_of_lt e)) v
    have := (passed h).1
    omega
  have ex : expanded p w k := Nat.lt_of_lt_of_le v y
  have z := threshold l a ex d h
  have j : edgeAge p (tailAt p w (k+1))≤edgeAge p (tailAt p w k) :=
    Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0<8) y)) _
  have := limit b
  omega

theorem fault (g : produces p) (l : liveStart w)
    (no : ¬Halts CTS.next CTS.halted (CTS.initial p w))
    (h : observe p ((Queue.code p).row w) t=true) : insideWrite p w t := by
  obtain ⟨j,s,u,a,b,d,e⟩ := enclosed no t
  have r : s<t := by
    rcases Nat.lt_or_eq_of_le d with r|r
    · exact r
    subst s
    exact False.elim (no ⟨j,(command g l a).mp h⟩)
  exact ⟨j,s,u,a,b,r,e,confined g l a b d e h⟩

theorem guarded (g : produces p) (l : liveStart w) :
    (∃t,¬insideWrite p w t ∧ observe p ((Queue.code p).row w) t=true) ↔
      Halts CTS.next CTS.halted (CTS.initial p w) := by
  constructor
  · rintro ⟨t,r,h⟩
    exact Classical.byContradiction fun y => r (fault g l y h)
  intro y
  obtain ⟨t,⟨k,o⟩,h⟩ := (faithful g l).mpr y
  exact ⟨t,regular o,h⟩

end Rule30.TrackLyric.West.Empty
