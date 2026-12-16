import Rule30.TrackLyricCrossing

/-! A predetermined path that transports an actual stationary reading
to a distant location. Within epoch n the first n+1 times replay
the first n+1 historical ticks. A fixed residue class suffices for
an observer reading a clocked physical register. Off that schedule
the path is ahead of the right front. -/
namespace Rule30.TrackLyric.Echo
open Ruler (frame)
set_option Elab.async false
set_option maxHeartbeats 650000

def age (t : Nat) := t-2^t.log2
def active (warm rate phase t : Nat) : Prop :=
  warm≤t.log2 ∧ age t≤t.log2 ∧ age t%rate=phase

instance (warm rate phase t : Nat) : Decidable (active warm rate phase t) := by
  unfold active
  infer_instance

def path (i : Int) (warm rate phase t : Nat) : Int :=
  if active warm rate phase t then ↑(2^t.log2:Nat)+i else ↑(t+t.log2+warm:Nat)

def threshold (b i : Int) (height : Nat) :=
  2*((b-i+height).toNat+(b+height).toNat)+10

def window (x : Row) (t : Nat) (i : Int) (height : Nat) :=
  fun (d : Fin height) (j : Nat) => run x (t+d.val) (i+j)

variable {x : Row} {b i : Int} {height t n warm rate phase : Nat}

theorem carries (blank : ∀j,b<j → x j=false) (l : threshold b i height≤n)
    (v : Nat) (a : v≤n) :
    window x (2^n+v) (↑(2^n:Nat)+i) height=window x v i height := by
  unfold threshold at l
  obtain ⟨q,e⟩ := Nat.pow_dvd_pow 2 (show 2*((n-1)/2)+1≤n by omega)
  funext d j
  let z := i+↑j-↑(v+d.val:Nat)
  have r := Epoch.period (Three.blank blank ((n-1)/2)) (v+d.val) q
    (z:=z) (by unfold z;omega)
  rw [←e,show v+d.val+2^n=2^n+v+d.val by omega] at r
  unfold frame at r
  rw [show z+↑(2^n+v+d.val:Nat)=↑(2^n:Nat)+i+j by unfold z;omega,
    show z+↑(v+d.val:Nat)=i+j by unfold z;omega] at r
  exact r

theorem unused (blank : ∀j,b<j → x j=false)
    (l : threshold b i height≤t.log2 ∨ threshold b i height≤warm) :
    window x t ↑(t+t.log2+warm:Nat) height=fun _ _ => false := by
  unfold threshold at l
  funext d j
  let z := b+↑(t+d.val:Nat)-(↑(t+t.log2+warm:Nat)+j)
  have r := Cascade.ahead x b blank (t+d.val) z (by unfold z;omega)
  unfold Cascade.frame at r
  rw [show b+↑(t+d.val:Nat)-z=↑(t+t.log2+warm:Nat)+j by unfold z;omega] at r
  exact r

theorem view (blank : ∀j,b<j → x j=false)
    (l : threshold b i height≤t.log2 ∨ threshold b i height≤warm) (rate phase : Nat) :
    window x t (path i warm rate phase t) height=
      if active warm rate phase t then window x (age t) i height else fun _ _ => false := by
  rw [path]
  split
  · rename_i e
    have k : threshold b i height≤t.log2 := l.elim id (fun m => Nat.le_trans m e.1)
    have nt : t≠0 := by intro z;subst t;unfold threshold at k;simp at k
    have m := carries blank k (age t) e.2.1
    rw [age,Nat.add_sub_of_le ((Nat.le_log2 nt).mp (Nat.le_refl _))] at m
    exact m
  exact unused blank l

theorem appears (v n : Nat) (l : v≤n) (s : warm≤n) (a : v%rate=phase) :
    (2^n+v).log2=n ∧ age (2^n+v)=v ∧ active warm rate phase (2^n+v) := by
  have e : (2^n+v).log2=n :=
    Epoch.inEpoch (Nat.le_add_right _ _) (by
      have := Nat.lt_two_pow_self (n:=n)
      rw [Nat.pow_succ]
      omega)
  have m : age (2^n+v)=v := by rw [age,e,Nat.add_sub_cancel_left]
  exact ⟨e,m,by rw [active,e,m];exact ⟨s,l,a⟩⟩

def reports (test : (Fin height → Nat → Bool) → Prop) (x : Row) (i : Int)
    (warm rate phase t : Nat) := test (window x t (path i warm rate phase t) height)

def sampled (test : (Fin height → Nat → Bool) → Prop) (x : Row) (i : Int)
    (rate phase : Nat) := ∃v,v%rate=phase ∧ test (window x v i height)

variable (test : (Fin height → Nat → Bool) → Prop)
    (quiet : ¬test (fun _ _ => false)) (blank : ∀j,b<j → x j=false)

include quiet blank in
theorem exactAt (l : threshold b i height≤t.log2 ∨ threshold b i height≤warm)
    (rate phase : Nat) :
    reports test x i warm rate phase t ↔
      active warm rate phase t ∧ test (window x (age t) i height) := by
  rw [reports,view blank l]
  split <;> simp_all

include blank in
theorem repeats (i : Int) (warm rate phase v : Nat) (l : v%rate=phase)
    (hit : test (window x v i height)) (n : Nat)
    (e : threshold b i height≤n) (f : warm≤n) (g : v≤n) :
    reports test x i warm rate phase (2^n+v) := by
  obtain ⟨z,q,a⟩ := appears v n g f l
  rw [reports,view blank (.inl (by rw [z];exact e)),if_pos a,q]
  exact hit

include quiet blank in
theorem recurring (i : Int) (warm rate phase : Nat) :
    (∀cut : Nat,∃t,cut≤t ∧ reports test x i warm rate phase t) ↔ sampled test x i rate phase := by
  constructor
  · intro f
    obtain ⟨t,l,a⟩ := f (2^threshold b i height)
    have p := Nat.two_pow_pos (threshold b i height)
    have z := (Nat.le_log2 (show t≠0 by omega)).mpr l
    obtain ⟨e,u⟩ := (exactAt test quiet blank (.inl z) _ _).mp a
    exact ⟨_,e.2.2,u⟩
  rintro ⟨v,a,hit⟩ cut
  let n := threshold b i height+warm+v+cut
  have p := Nat.lt_two_pow_self (n:=n)
  exact ⟨2^n+v,by unfold n at *;omega,repeats test blank i warm rate phase v a hit n
    (by unfold n;omega) (by unfold n;omega) (by unfold n;omega)⟩

include quiet blank in
theorem once (l : threshold b i height≤warm) (rate phase : Nat) :
    (∃t,reports test x i warm rate phase t) ↔ sampled test x i rate phase := by
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨a,r⟩ := (exactAt test quiet blank (.inr l) _ _).mp h
    exact ⟨_,a.2.2,r⟩
  intro h
  obtain ⟨t,_,e⟩ := (recurring test quiet blank i warm rate phase).mpr h 0
  exact ⟨t,e⟩

end Rule30.TrackLyric.Echo
