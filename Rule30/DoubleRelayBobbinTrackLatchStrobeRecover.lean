import Rule30.DoubleRelayBobbinTrackLatchStrobeShort

/-! Exact soundness from any two received strobe dates, including
short gaps. Nineteen commands suffice precisely when the later head
is low. All longer gaps accept a short one-high initial tape. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Strobe
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass
open TrackClock (strobes)
open Interval (oddPart)
set_option Elab.async false

def Enough (k t : Nat) (y : Word) :=
  k+20≤t ∨ k+19=t ∧ y.headD false=false

theorem same_prefix (u v : Word) (q z : Nat) (y : Word) (s : z<20)
    (l : u.length≤z)
    (f : factor u*q+Queue.body u+4=2^(3*z)*(Queue.body y+4))
    (h : (factor u*q+Queue.body v+4)%2^60=0) :
    v.take z=u ∧ 2^(60-3*z) ∣ Queue.body (v.drop z)+(Queue.body y+4) := by
  obtain ⟨c,e⟩ := Nat.dvd_of_mod_eq_zero h
  have a : Queue.body v+2^(3*z)*(Queue.body y+4)=Queue.body u+2^60*c := by omega
  rw [show (60:Nat)=3*z+(60-3*z) by omega,Nat.pow_add,Nat.mul_assoc,prefix_body v z,
      Nat.add_assoc,←Nat.mul_add] at a
  have g (w : Word) (k : w.length≤z) : Queue.body w<2^(3*z) :=
    Nat.lt_of_lt_of_le (Queue.bounded w) (Nat.pow_le_pow_right (by decide) (by omega))
  have b := congrArg (fun i : Nat => i%2^(3*z)) a
  dsimp only at b
  rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (g _ (by rw [List.length_take];omega)),Nat.mod_eq_of_lt (g u l)] at b
  rw [b] at a
  refine ⟨?_,c,Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) (Nat.add_left_cancel a)⟩
  apply Queue.Fast.tape
  rw [b,Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Queue.bounded u)
    (Nat.pow_le_pow_right (by decide) (by omega)))]

private theorem finish (u v : Word) (q z : Nat) (y : Word) (s : z<20)
    (l : u.length≤z) (p : 0<Shape.highs u) (t : Interval.terminal v)
    (f : factor u*q+Queue.body u+4=2^(3*z)*(Queue.body y+4))
    (h : (factor u*q+Queue.body v+4)%2^60=0) :
    z=19 ∧ y.headD false=false ∧ u=v := by
  obtain ⟨e,b⟩ := same_prefix u v q z y s l f h
  have a : Shape.highs (v.drop z)=0 := by
    have := Shape.highs_add (v.take z) (v.drop z)
    rw [List.take_append_drop,e,t.2] at this
    omega
  have g : z=19 := by
    apply Classical.byContradiction
    intro g
    obtain ⟨c,d⟩ := Nat.dvd_trans (Nat.pow_dvd_pow 2 (show 4≤60-3*z by omega)) b
    have i := octal_digit y
    cases k : v.drop z with
    | nil =>
      rw [k,Queue.body] at d
      omega
    | cons v' w =>
      rw [k,Queue.body] at d
      rw [k,show Shape.highs (v'::w)=Shape.highs [v']+Shape.highs w
        from Shape.highs_add [v'] w] at a
      cases v'
      · have := Queue.twice w
        simp [Bool.toNat] at d
        omega
      change 1+Shape.highs w=0 at a
      omega
  subst z
  rw [List.take_of_length_le (Nat.le_of_lt_succ t.1)] at e
  rw [List.drop_eq_nil_of_le (Nat.le_of_lt_succ t.1),Queue.body] at b
  refine ⟨rfl,?_,e.symm⟩
  cases y with
  | nil => rfl
  | cons y w =>
    cases y
    · rfl
    change 8∣0+(6+8*Queue.body w+4) at b
    omega

variable {p : CTS.Program} {w : Word} {k t : Nat}

theorem recover (live : ∀i,line p w i≠[]) (wide : 5≤(line p w k).length)
    (l : k<t) (e : Nat) {v : Word} (tv : Interval.terminal v) :
    Match (2^e*(strobes p w t-strobes p w k)) v ↔
      Enough k t (line p w t) ∧ line p w k=v := by
  let q := oddPart (2^e*(strobes p w t-strobes p w k))
  have g := gap live l e
  have pos := positive live k
  have pv : 0<Shape.highs v := by rw [tv.2];decide
  by_cases a : k+20≤t
  · rw [decoded live a e tv.1 pos pv,and_iff_right (show Enough k t _ from Or.inl a)]
  constructor
  · intro h
    change (factor v*q+Queue.body v+4)%2^60=0 at h
    have s : 3≤t-k := by
      apply Nat.le_of_not_lt
      intro r
      obtain ⟨m,f⟩ := partial_gap live l e (by omega)
      exact too_short _ _ _ _ _ wide (by omega) (by omega) f h
    have b : (factor (line p w k)*q+Queue.body (line p w k)+4)%512=0 := by
      unfold q
      rw [g]
      exact Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right_of_dvd
        (Nat.pow_dvd_pow 2 (show 9≤3*(t-k) by omega)) _)
    rw [←same _ _ q pos pv b (by omega)] at h
    by_cases j : t-k<(line p w k).length
    · obtain ⟨m,f⟩ := partial_gap live l e (Nat.le_of_lt j)
      exact (no_borrow _ _ _ _ _ (by omega) j (Or.inr tv.1) f h).elim
    obtain ⟨r,y,z⟩ := finish _ _ _ _ _ (by omega) (by omega) pos tv g h
    exact ⟨Or.inr ⟨by omega,y⟩,z⟩
  rintro ⟨d,rfl⟩
  have m := d.resolve_left a
  rw [Match,g,show t-k=19 by omega]
  have b : 8∣Queue.body (line p w t)+4 := by
    obtain ⟨u,r,e⟩ := List.exists_cons_of_ne_nil (live t)
    have f := m.2
    rw [e] at f
    change u=false at f
    rw [e,f,Queue.body]
    simp [Bool.toNat]
    omega
  have c := Nat.mul_dvd_mul (Nat.dvd_refl (2^57)) b
  exact Nat.mod_eq_zero_of_dvd c

variable {P v : Word} {H : Prop} {r : Nat → Nat}

theorem exact_hit (h : Emitter P v H) (b : ∀i,r i<r (i+1)) (a e i j : Nat)
    (l : 0<j) :
    hit (received (table P) (Weave.input v) r a e (i+j) -
        received (table P) (Weave.input v) r a e i) ↔
      Enough (r i) (r (i+j)) (line (table P) (Weave.input v) (r (i+j))) ∧
        Interval.terminal (line (table P) (Weave.input v) (r i)) := by
  rw [interval _ _ b]
  have d : r i<r (i+j) := Nat.lt_of_lt_of_le (by omega : r i<r i+j) (Interval.grows b i j)
  have c : ∀i,line (table P) (Weave.input v) i≠[] := h.ongoing
  constructor
  · rintro ⟨u,t,f⟩
    obtain ⟨z,y⟩ := (recover c (width h _) d e t).mp f
    exact ⟨z,y.symm ▸ t⟩
  rintro ⟨z,t⟩
  exact ⟨_,t,(recover c (width h _) d e t).mpr ⟨z,rfl⟩⟩

def pair (f : Nat → Nat) := ∃i j,i<j ∧ hit (f j-f i)

theorem any_pair (h : Emitter P v H) (b : ∀i,r i<r (i+1)) (a e : Nat) :
    pair (received (table P) (Weave.input v) r a e) ↔ H := by
  constructor
  · rintro ⟨i,j,l,d⟩
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt l)
    exact Interval.small h _ ((exact_hit h b a e i n (by omega)).mp d).2
  intro g
  obtain ⟨i,d⟩ := (occurs h b a e).mpr g
  exact ⟨i,i+20,by omega,d⟩

end Rule30.DoubleRelay.Bobbin.Track.Latch.Strobe
