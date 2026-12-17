import Rule30.TrackLyricWestProbeTapsOpen

/-! A westbound comparison uses the complemented age digit in
each positive tap. Its two-way propagation delay is exactly the
weight of that digit. The boundary digit needs no correction. -/
namespace Rule30.TrackLyric.West.Probe.Sync.Relay.Grid.Ripple
set_option Elab.async false
set_option maxHeartbeats 1750000
set_option maxRecDepth 1500

abbrev Cache := Nat → Nat → Pair

def same (base : Bool) (c : Chip) (target : Bool) :=
  !c.tap || decide ((if base then c.digit else !c.digit)=target)
def localOK (v : Cache) (t x : Nat) :=
  same (decide (x=0)) (array t x) (v t x).1
def check (v : Cache) : Nat → Nat → Bool
  | 0,_ => false
  | t+1,x => localOK v (t+1) x && ((v (t+1) x).2 || check v t (x+1))

/-- The frontier flag is correct through the last tap. Only tap
locations have to contain meaningful target bits. -/
def stored (v : Cache) (m d S : Nat) :=
  ∀t x,x≤site m → S+x≤t →
    ((v t x).2=true ↔ x=site m) ∧
    ∀j,x=site j → (v t x).1=d.testBit j

variable {v : Cache} {t x F m j d S : Nat}

theorem combine (l : F<t)
    (g : ∀x,x≤F → ((v (t-x) x).2=true ↔ x=F)) (a : x≤F) :
    check v (t-x) x=true ↔ ∀y,x≤y → y≤F → localOK v (t-y) y=true := by
  generalize e : F-x=n
  induction n generalizing x with
  | zero =>
    have e : x=F := by omega
    subst x
    have b := (g F (Nat.le_refl _)).mpr rfl
    have k : t-F=t-(F+1)+1 := by omega
    rw [k] at b
    rw [k,check,b,Bool.true_or,Bool.and_true]
    constructor
    · intro r y i u
      have e : y=F := by omega;
      subst y
      rw [k];exact r
    intro r
    rw [←k];exact r _ (Nat.le_refl _) (Nat.le_refl _)
  | succ n ih =>
    have b : (v (t-x) x).2=false := Bool.eq_false_iff.mpr (mt (g _ a).mp (by omega))
    have k : t-x=t-(x+1)+1 := by omega
    rw [k] at b
    rw [k,check,b,Bool.false_or,Bool.and_eq_true,ih (x:=x+1) (by omega) (by omega),←k]
    constructor
    · rintro ⟨p,q⟩ y i u
      by_cases c : x=y
      · subst y;exact p
      exact q _ (by omega) u
    intro r
    exact ⟨r _ (Nat.le_refl _) a,fun y i u => r y (by omega) u⟩

theorem paired (j : Nat) :
    (if site j=0 then 0 else 2^j)=2*site j := by
  cases j with
  | zero => rfl
  | succ j =>
    rw [site,if_neg (Nat.ne_of_gt (Nat.two_pow_pos _)),Nat.pow_succ']

theorem tapValue (j t : Nat) (l : 2^j≤t-2*site j) :
    array (t-site j) (site j)=counter j (t-2*site j) := by
  have := Nat.two_pow_pos j
  rw [show t-site j=t-2*site j+site j by omega]
  exact exposed l

theorem corrected (j t : Nat) (l : 2^j≤t-2*site j) (b : Bool) :
    same (decide (site j=0)) (array (t-site j) (site j)) b=true ↔ t.testBit j=b := by
  rw [tapValue j t l,same,counter]
  by_cases z : site j=0
  · simp [z]
  have k := paired j
  rw [if_neg z] at k
  have p := Nat.two_pow_pos j
  have h : t.testBit j= !(t-2*site j).testBit j := by
    have r := Nat.testBit_two_pow_add_eq (t-2*site j) j
    rw [show 2^j+(t-2*site j)=t by omega] at r
    exact r
  simp [h,z]

theorem residue (t d m : Nat) :
    t%2^(m+1)=d%2^(m+1) ↔ ∀j,j≤m → t.testBit j=d.testBit j := by
  constructor
  · intro e j l
    have a := congrArg (fun x : Nat => x.testBit j) e
    simpa [show j<m+1 by omega] using a
  intro h
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
  by_cases e : j≤m
  · rw [h j e]
  rw [decide_eq_false (by omega)];rfl

theorem compareAge (a : stored v m d S) (l : 2^m≤S) (u : S+2*site m≤t) :
    check v t 0=true ↔ t%2^(m+1)=d%2^(m+1) := by
  have p := Nat.two_pow_pos m
  have g (x : Nat) (e : x≤site m) := a (t-x) x e (by omega)
  have h (j : Nat) (e : j≤m) : 2^j≤t-2*site j := by
    have r := mono e
    have y := Nat.pow_le_pow_right (by decide : 0<2) e
    omega
  have z := combine (v:=v) (t:=t) (F:=site m) (by omega)
    (fun x e => (g x e).1) (Nat.zero_le _)
  rw [Nat.sub_zero] at z
  rw [z,residue]
  constructor
  · intro y j e
    have r := y (site j) (Nat.zero_le _) (mono e)
    rw [localOK,(g _ (mono e)).2 j rfl] at r
    exact (corrected _ _ (h j e) _).mp r
  intro y x _ e
  obtain ⟨j,b,c⟩ := segment x
  have r := ordered.mp (Nat.le_trans b e)
  by_cases k : x=site j
  · subst x
    rw [localOK,(g _ e).2 j rfl]
    exact (corrected _ _ (h j r) _).mpr (y j r)
  rw [localOK,array,if_pos (by omega),bank j x b c,if_neg k]
  rfl

end Rule30.TrackLyric.West.Probe.Sync.Relay.Grid.Ripple
