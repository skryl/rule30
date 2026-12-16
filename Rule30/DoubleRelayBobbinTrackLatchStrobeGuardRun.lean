import Rule30.DoubleRelayBobbinTrackLatchStrobeGuard
import Rule30.DoubleRelayBobbinTrackLatchStrobeCache

/-! A 63-bit normalized interval check reduces the maximum wait after
lock to twenty retained intervals, still with a single saved date. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Strobe.Guard
open HiddenTile.Ivy.Fifo (Word line)
open TrackClock (strobes)
set_option Elab.async false

def held (f : Nat → Nat) : Nat → Nat
  | 0 => f 0
  | i+1 =>
    let x := held f i
    if refresh (f (i+1)-x) then f (i+1) else x

def hits (f : Nat → Nat) (i : Nat) := classify (f (i+1)-held f i)

variable {p : CTS.Program} {w : Word} {r : Nat → Nat} {i j : Nat}

theorem bound (live : ∀i,line p w i≠[]) (b : ∀i,r i<r (i+1)) (a e i : Nat) :
    ∃j,j≤i ∧ r i<r j+21 ∧ held (received p w r a e) i=received p w r a e j := by
  induction i with
  | zero => exact ⟨0,Nat.le_refl _,by omega,rfl⟩
  | succ i ih =>
    obtain ⟨j,d,_,u⟩ := ih
    rw [held,u]
    split
    · exact ⟨i+1,Nat.le_refl _,by omega,rfl⟩
    rename_i g
    rw [Cache.compare _ _ b _ _ d] at g
    exact ⟨j,by omega,Nat.lt_of_not_ge (fun l => g (ready live l e)),rfl⟩

variable {P v : Word} {H : Prop}

theorem sound (h : Emitter P v H) (b : ∀i,r i<r (i+1)) (a e i : Nat)
    (d : hits (received (table P) (Weave.input v) r a e) i=true) : H := by
  have live : ∀i,line (table P) (Weave.input v) i≠[] := h.ongoing
  obtain ⟨j,l,_,u⟩ := bound live b a e i
  rw [hits,u,classified] at d
  exact (any_pair h b a e).mp ⟨j,i+1,by omega,d⟩

theorem short (h : Emitter P v H) (e : Nat) {k t : Nat} (l : k<t)
    (x : Interval.terminal (line (table P) (Weave.input v) k))
    (y : Interval.terminal (line (table P) (Weave.input v) t))
    (n : ¬classify (2^e*(strobes (table P) (Weave.input v) t-
      strobes (table P) (Weave.input v) k))=true) :
    t<k+20 ∧ ¬refresh (2^e*(strobes (table P) (Weave.input v) t-
      strobes (table P) (Weave.input v) k))=true := by
  have live : ∀i,line (table P) (Weave.input v) i≠[] := h.ongoing
  have s : ¬Enough k t (line (table P) (Weave.input v) t) :=
    fun g => n ((classified _).mpr ⟨_,x,(recover live (width h k) l e x).mpr ⟨g,rfl⟩⟩)
  have u := Nat.lt_of_not_ge (show ¬k+20≤t from fun g => s (Or.inl g))
  refine ⟨u,?_⟩
  rw [refresh,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  intro g
  obtain ⟨d,c⟩ := g.resolve_left n
  have a := nineteen h l e y d
  have w : High (initial P v) t := by
    change (line (table P) (Weave.input v) t).head?=some true
    have r : ¬(line (table P) (Weave.input v) t).headD false=false :=
      fun q => s (Or.inr ⟨by omega,q⟩)
    cases z : (line (table P) (Weave.input v) t) <;> simp [z] at r ⊢
    exact r
  exact c (blocked h e (by omega) x y w)

theorem windows (h : Emitter P v H) (b : ∀i,r i<r (i+1)) (a e : Nat) (x : H) :
    ∃n,∀i,n≤i → ∃k,i≤k ∧ k<i+20 ∧
      hits (received (table P) (Weave.input v) r a e) k=true := by
  let p := table P
  let w := Weave.input v
  let f := received p w r a e
  have live : ∀i,line p w i≠[] := h.ongoing
  obtain ⟨n,y⟩ := Interval.eventual h x
  refine ⟨n+20,fun i m => ?_⟩
  obtain ⟨j,d,s,u⟩ := bound live b a e i
  have l := Cache.distance b (by omega : 0≤i)
  have x0 := y (r j) (by omega)
  apply Classical.byContradiction
  intro g
  have step (z : Nat) (k : z≤20) :
      held f (i+z)=f j ∧ (z=0 ∨ r (i+z)<r j+20) := by
    induction z with
    | zero => exact ⟨u,Or.inl rfl⟩
    | succ z ih =>
      have q := (ih (by omega)).1
      have rj : j≤i+z := by omega
      have c := Nat.lt_of_le_of_lt (Missing.ordered b _ _ rj) (b (i+z))
      have w0 : ¬hits f (i+z)=true := fun t => g ⟨i+z,by omega,by omega,t⟩
      rw [hits,q] at w0
      have eq : f (i+z+1)-f j=2^e*(strobes p w (r (i+z+1))-strobes p w (r j)) :=
        Cache.compare p w b a e rj
      rw [eq] at w0
      have out := short h e c x0 (y _ (by omega)) w0
      rw [←Nat.add_assoc,held,q,eq,if_neg out.2]
      exact ⟨rfl,Or.inr out.1⟩
  have := (step 20 (by decide)).2
  have := Interval.grows b i 20
  have := Missing.ordered b _ _ d
  omega

theorem detects (h : Emitter P v H) (b : ∀i,r i<r (i+1)) (a e n : Nat) :
    (∃k,n≤k ∧ hits (received (table P) (Weave.input v) r a e) k=true) ↔ H := by
  constructor
  · rintro ⟨k,_,z⟩
    exact sound h b a e k z
  intro g
  obtain ⟨i,u⟩ := windows h b a e g
  obtain ⟨k,l,_,z⟩ := u (i+n) (by omega)
  exact ⟨k,by omega,z⟩

end Rule30.DoubleRelay.Bobbin.Track.Latch.Strobe.Guard
