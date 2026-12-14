import Rule30.ForwardReachLink

/-!
At each epoch the old prefix is restored and at least one new
one occurs beyond a gap longer than the old prefix. The epoch
dates depend only on the initial extent, never on the data.
-/
namespace Rule30.ForwardReach
open RingScan ForwardWall

def power (r : Nat) := r+r+12802

def period (r : Nat) := 2^power r

def extend (r : Nat) := r+2*period r

def radius (r : Nat) : Nat → Nat
  | 0 => r
  | n+1 => extend (radius r n)

def epoch (r : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => epoch r n+period (radius r n)

def base (x : Tape) (r n : Nat) := steps x (epoch r n)

/-- First one beyond the guaranteed blank part. -/
def find (x : Tape) (r : Nat) :=
  seek x (power r) (extend r-power r)

def link (x : Tape) (r n : Nat) : Link :=
  ⟨radius r n,find (base x r (n+1)) (radius r n)⟩

structure Source (x : Tape) (r : Nat) (q : Bool) : Prop where
  edge : Edge x r
  initial : ∃ w, Leading x r w ∧ Settles w q

structure Ready (x : Tape) (r : Nat) (q : Bool) : Prop where
  space : 29≤r
  leads : ∃ w, Leading x r w ∧ Warm w q

structure Live (x : Tape) (r n : Nat) (l : Link) : Prop where
  armed : Armed (base x r n) l
  fits : l.d+4≤radius r n

variable {x y : Tape} {r n m i : Nat} {l : Link} {q : Bool}

theorem long (r : Nat) : r+r+12802<period r := Nat.lt_two_pow_self

theorem rise_radius (r n : Nat) : radius r n+12802<radius r (n+1) := by
  have := long (radius r n)
  rw [radius,extend]
  omega

theorem early (r n : Nat) : n≤radius r n := by
  induction n with
  | zero => omega
  | succ n ih => have := rise_radius r n;omega

theorem radius_le (r : Nat) (h : i≤n) : radius r i≤radius r n := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step n _ ih =>
    change radius r i≤radius r (n+1)
    have := rise_radius r n
    omega

theorem interval (r n : Nat) : epoch r n+radius r n+12802<epoch r (n+1) := by
  have := long (radius r n)
  rw [epoch]
  omega

theorem period16 (r : Nat) : period r%16=0 := by
  have h : power r=4+(power r-4) := by unfold power;omega
  rw [period,h,Nat.pow_add]
  exact Nat.mul_mod_right _ _

theorem returns (x : Tape) (r d : Nat) (l : d≤r) :
    Through (steps x (period r)) x d := by
  intro i h
  have z := cyclic x 0 (power r) i (by unfold power;omega)
  rw [Nat.zero_add,steps] at z
  exact z

theorem next_base (x : Tape) (r n : Nat) :
    base x r (n+1)=steps (base x r n) (period (radius r n)) := by
  rw [base,epoch,steps_add]
  rfl

theorem restored (x : Tape) (r n : Nat) : Through (base x r (n+1)) (base x r n) (radius r n) := by
  rw [next_base]
  exact returns _ _ _ (Nat.le_refl _)

theorem since (x : Tape) (r : Nat) (h : i≤n) :
    Through (base x r n) (base x r i) (radius r i) := by
  induction h with
  | refl => exact fun _ _ => rfl
  | @step n e ih =>
    exact fun k hk => (restored x r n _ (Nat.le_trans hk (radius_le r e))).trans (ih k hk)

theorem Source.at_epoch (h : Source x r q) (n : Nat) :
    Source (base x r n) (radius r n) q ∧
    (0<n → Leading (base x r n) (radius r n) (signal q)) := by
  induction n with
  | zero => exact ⟨h,by omega⟩
  | succ n ih =>
    obtain ⟨⟨e,w,g,u⟩,_⟩ := ih
    have z := g.travel e (period (radius r n))
    have eq : flow w (period (radius r n))=signal q := by
      have := long (radius r n)
      rw [settled u _ (by omega),signal,wave,wave,Nat.add_mod,period16]
      simp
    rw [eq] at z
    rw [next_base,radius]
    exact ⟨⟨e.march _,_,z,(signal_warm _).2.1⟩,fun _ => z⟩

theorem Source.ready (h : Source x r q) (p : 0<n) :
    Ready (base x r n) (radius r n) q := by
  have b : 29≤radius r n := by
    cases n with
    | zero => omega
    | succ n => have := rise_radius r n;omega
  exact ⟨b,_,(h.at_epoch n).2 p,signal_warm q⟩

theorem Source.gap (h : Source x r q) (n : Nat) :
    let l := link x r n
    power l.f≤l.d ∧ l.d+4255≤radius r (n+1) ∧
    base x r (n+1) l.d=true ∧ Blank (base x r (n+1)) l.f l.d := by
  dsimp only [link]
  let y := base x r (n+1)
  let a := radius r n
  let b := radius r (n+1)
  have big : power a+4255≤b := by
    have := long a
    change power a+4255≤extend a
    unfold extend power
    omega
  have mark : y (b-4255)=true := by
    exact (((h.at_epoch (n+1)).2 (by omega)).bit 4255 (by decide) (show 4255≤b by omega)).trans (tap q).2
  obtain ⟨u,v,z,k⟩ := found y (power a) (b-power a) (by
    rw [Nat.add_sub_of_le (by omega)]
    exact (h.at_epoch (n+1)).1.edge.bit)
  change power a≤find y a at u
  change find y a≤power a+(b-power a) at v
  change ∀ i, power a≤i → i<find y a → y i=false at k
  change power a≤find y a ∧ find y a+4255≤b ∧
    y (find y a)=true ∧ Blank y a (find y a)
  refine ⟨u,?_,z,?_⟩
  · by_cases c : b-4255<find y a
    · have eq := (k _ (by omega) c).symm.trans mark
      exact False.elim (Bool.false_ne_true eq)
    omega
  intro i p e
  by_cases l : power a≤i
  · exact k i l e
  have e₀ : base x r n i=false := (h.at_epoch n).1.edge.after i p
  have t := cyclic (base x r n) 0 (power a) i (by omega)
  rw [Nat.zero_add,steps,e₀] at t
  unfold y
  rw [next_base]
  exact t

theorem Source.install (h : Source x r q) (a : Ready (base x r n) (radius r n) q) :
    Live x r (n+1) (link x r n) ∧
    (link x r n).command (base x r (n+1))=q := by
  let l := link x r n
  obtain ⟨b,c,d,e⟩ := h.gap n
  obtain ⟨f,w,u,v⟩ := a
  have g := u.copy (restored x r n)
  have j : l.command (base x r (n+1))=q := (g.bit 29 (by decide) f).trans v.1
  change power l.f≤l.d at b
  change l.d+4255≤radius r (n+1) at c
  unfold power at b
  refine ⟨⟨⟨f,?_,e,d,w,g,?_⟩,?_⟩,j⟩
  · change l.f+12802≤l.d;omega
  · rw [j];exact v
  · change l.d+4≤radius r (n+1);omega

theorem Live.later (a : Live x r n l) (e : n≤m) : Live x r m l := by
  have := a.fits
  have := radius_le r e
  exact ⟨a.armed.copy ((since x r e).short (by omega)),by omega⟩

theorem Live.command (a : Live x r n l) (e : n≤m) :
    l.command (base x r m)=l.command (base x r n) := by
  have := a.fits
  have := a.armed.range
  exact since x r e _ (by unfold Link.tap;omega)

theorem Live.time (a : Live x r n l) :
    epoch r n+l.use<epoch r (n+1) := by
  have := interval r n
  have := a.fits
  have := l.dates
  omega

theorem Source.retained (h : Source x r q) (p : 0<i) (e : i<n) :
    Live x r n (link x r i) ∧ (link x r i).command (base x r n)=q := by
  obtain ⟨a,b⟩ := h.install (h.ready p)
  exact ⟨a.later e,(a.command e).trans b⟩

theorem Source.disjoint (h : Source x r q) (e : i<n) :
    (link x r i).d+4226≤(link x r n).tap := by
  have a := (h.gap i).2.1
  have b := radius_le r (show i+1≤n from e)
  change (link x r i).d+4226≤radius r n-29
  omega

theorem Source.distance (h : Source x r q) (n : Nat) :
    (link x r n).tap+n+12831≤(link x r n).d+29 ∧
    (0<n → (link x r n).tap+n+12831≤(link x r n).d) := by
  have a := (h.gap n).1
  have := early r n
  change radius r n+radius r n+12802≤(link x r n).d at a
  change radius r n-29+n+12831≤_ ∧ (0<n → radius r n-29+n+12831≤_)
  exact ⟨by omega,fun e => by have := (h.ready e).space;omega⟩

theorem automatic : Source single 0 true := ⟨single_edge,1,one_leads,one_settles⟩

end Rule30.ForwardReach
