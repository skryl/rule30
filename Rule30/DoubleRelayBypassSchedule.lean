import Rule30.DoubleRelayBypassCount

/-!
An exact list of every common DECJZ X visit after the first
selector and through the return to k. This includes all the ticks
between launches. The selected register controls the list length.
-/
namespace Rule30.Two.RelayBypass
open RelayBits (gap slots span parity result Prefix)
open RelayRuler (extent padding)
open Choice.Index (tag)

variable {k a i n t b : Nat}

theorem inside (k a : Nat) (e : Bool) {r : Nat} (l : r∈schedule k a e) :
    1036≤r ∧ r≤delay (groups k a) k := by
  rw [schedule,includes] at l
  rcases l with rfl|⟨j,u,rfl⟩
  · have := bigger k a;unfold delay;omega
  have h : j<a := by split at u <;> omega
  have := bigger k j
  have := more k h
  unfold delay;omega

private theorem expected (p : 0<k) (a : Nat) (e : Bool) (l : n<2*groups k a) (h : 2*k≤n)
    (f : t<1040) :
    (t=4 ∧ ∃ w, Prefix (groups k a) w ∧ n=2*w ∧ selected (groups k a) w (!parity k ^^ e)=true) ↔
      wait (groups k a) n+t∈schedule k a e := by
  rw [schedule,includes]
  constructor
  · rintro ⟨rfl,w,q,rfl,u⟩
    rcases kinds (by omega) q with rfl|⟨j,m,rfl⟩
    · exact Or.inl (by unfold delay wait;omega)
    have b : j<a := by
      by_cases z : j=a
      · subst j;omega
      omega
    rw [selected,dense k b,digit p] at u
    have s : e=false := by cases e <;> cases parity k <;> simp_all
    exact Or.inr ⟨j,by rw [s];exact b,by unfold delay wait;omega⟩
  rintro (q|⟨j,m,q⟩)
  · have := bigger k a
    unfold delay wait at q
    exact ⟨by omega,k,(normal p a).1,by omega,by rw [selected,(normal p a).2];rfl⟩
  have s : e=false := by cases e <;> simp_all
  have u : j<a := by rw [s] at m;exact m
  have := more k u
  unfold delay wait at q
  refine ⟨by omega,groups k j,ladder k (by omega),by omega,?_⟩
  rw [selected,dense k u,digit p,s]
  cases parity k <;> rfl

theorem timeline (p : 0<k) (a : Nat) (g e : Bool)
    (hb : tag (extent 0 (groups k a))+↑(1040*slots 0 (groups k a)+8:Nat)≤b)
    (t : Nat) (h : 1036≤t) (l : t≤delay (groups k a) k) :
    shared (run (switched 0 (groups k a) g e) t) b ↔ t∈schedule k a e := by
  let d := groups k a
  let n := 2*d-(t+4)/1040
  let r := (t+4)%1040
  have v := bigger k a
  have q : n<2*d ∧ 2*k≤n ∧ r<1040 ∧ r≤1040*n+8 ∧ wait d n+r=t := by
    unfold n d r wait
    unfold delay at l
    omega
  have u := RelayBypass.all 0 (groups k a) g e (n:=n)
    (by rw [residual];exact q.1) q.2.2.1 q.2.2.2.1 hb
  dsimp only at u
  rw [residual,bit p] at u
  have j := u.trans (expected p a e q.1 q.2.1 q.2.2.1)
  unfold d at q
  rw [q.2.2.2.2] at j
  exact j

private theorem noBranch (z : Row) (c : Int) (s k t : Nat) (h : 4<t)
    {q : Config PC} (l : inspect z c s k t=some q) (p : q.pc=.branch) : False := by
  rw [inspect,if_neg (by omega),if_neg (by omega)] at l
  split at l
  · rw [launchPC] at l
    have := checkpoint_branch l p
    omega
  split at l
  · contradiction
  split at l
  · split at l
    · have r := Option.some.inj l
      subst q
      unfold finish endPC at p
      split at p <;> contradiction
    contradiction
  have := checkpoint_branch l p
  omega

theorem firstGap (x y : Nat) (g e : Bool) {t : Nat}
    (hb : tag (extent x y)+↑(1040*slots x y+8:Nat)≤b)
    (d : 0<gap x y) (p : 0<t) (l : t<1036) :
    ¬shared (run (switched x y g e) t) b := by
  have a := (matched x y g e).advance t
  rw [Nat.add_assoc] at a
  have := size x y
  rintro ⟨q,e,h⟩
  rw [observed a (by omega) (by omega) (by omega)] at e
  exact noBranch _ _ _ _ _ (by omega) e h

theorem complete (p : 0<k) (a : Nat) (g e : Bool)
    (hb : tag (extent 0 (groups k a))+↑(1040*slots 0 (groups k a)+8:Nat)≤b)
    (t : Nat) (h : 0<t) (l : t≤delay (groups k a) k) :
    shared (run (switched 0 (groups k a) g e) t) b ↔ t∈schedule k a e := by
  by_cases b0 : t<1036
  · have := bigger k a
    exact iff_of_false (firstGap _ _ _ _ hb (by rw [residual];omega) h b0)
      (fun v => Nat.not_le.mpr b0 (inside _ _ _ v).1)
  exact timeline p a g e hb _ (by omega) l

theorem count (p : 0<k) (a : Nat) (g e : Bool)
    (hb : tag (extent 0 (groups k a))+↑(1040*slots 0 (groups k a)+8:Nat)≤b) :
    let ts := schedule k a e
    ts.Pairwise (· < ·) ∧ ts.length=(if e then 1 else a+1) ∧
    (∀ t∈ts, 1036≤t ∧ t≤delay (groups k a) k) ∧
    (∀ t, 0<t → t≤delay (groups k a) k →
      (shared (run (switched 0 (groups k a) g e) t) b ↔ t∈ts)) :=
  ⟨(distinct _ _ _).1,(distinct _ _ _).2,fun _ h => inside _ _ _ h,complete p a g e hb⟩

end Rule30.Two.RelayBypass
