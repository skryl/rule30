import Rule30.DoubleRelayBobbinTrackPostPureBand

/-! For a fixed hop design at most one bit can be sent on
arbitrarily deep flights, even across different periodic exteriors.
This obstruction does not require a terminal marker or a change
of control at the receiver. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Pure
open TrackChime.Courier
set_option Elab.async false

def Deep (n : Nat) (x : Row) (b : Bool) :=
  ∀M,∃t k, M≤t ∧ t+M≤period n*k ∧ Band n x t k b

variable {n : Nat} {x y : Row} {b c : Bool}

private theorem color (r : Nat)
    (g : ∀M,∃t k, M≤t ∧ t+M≤period n*k ∧ Band n x t k b ∧ t%period n<r) :
    ∃z,∀M,∃t k, M≤t ∧ t+M≤period n*k ∧ Band n x t k b ∧ t%period n=z := by
  induction r with
  | zero =>
    obtain ⟨_,_,_,_,_,e⟩ := g 0
    omega
  | succ r ih =>
    by_cases a : ∀M,∃t k, M≤t ∧ t+M≤period n*k ∧ Band n x t k b ∧ t%period n=r
    · exact ⟨r,a⟩
    obtain ⟨cut,p⟩ := Classical.not_forall.mp a
    apply ih
    intro M
    obtain ⟨t,k,l,u,s,b'⟩ := g (M+cut)
    have v : t%period n≠r := fun h => p ⟨t,k,by omega,by omega,s,h⟩
    exact ⟨t,k,by omega,by omega,s,by omega⟩

theorem inevitable (h : Tail x) (d : Deep n x b) : Compulsory n b := by
  obtain ⟨M,v⟩ := eventual h n
  have p : 0<period n := by unfold period;omega
  obtain ⟨r,e⟩ := color (n:=n) (x:=x) (b:=b) (period n) (fun m => by
    obtain ⟨t,k,l,u,s⟩ := d m
    exact ⟨t,k,l,u,s,Nat.mod_lt _ p⟩)
  obtain ⟨t,k,_,w,g,c⟩ := e M
  obtain ⟨s,j,l,u,y,a⟩ := e (t+1+M+period n*(k+4))
  have z : k+4<j := by
    apply Nat.lt_of_not_ge
    intro f
    have := Nat.mul_le_mul_left (period n) f
    omega
  exact intercept (c.trans a.symm) (by omega) z (v t k b w g) (v s j b (by omega) y).left

theorem constant (h : Tail x) (g : Tail y) (a : Deep n x b) (e : Deep n y c) : b=c :=
  unique (inevitable h a) (inevitable g e)

theorem conflict (h : Tail x) (g : Tail y) (a : Deep n x false) (e : Deep n y true) :
    False := Bool.false_ne_true (constant h g a e)

/-- For each hop design there is a bit unavailable to all periodic
sources beyond a source-dependent cutoff. -/
theorem missing (n : Nat) :
    ∃b : Bool,∀x : Row,Tail x → ∃M,∀t k,M≤t → t+M≤period n*k → ¬Band n x t k b := by
  have a : ∃b : Bool,¬Compulsory n b := by
    by_cases h : Compulsory n true
    · exact ⟨false,fun g => Bool.false_ne_true (unique g h)⟩
    exact ⟨true,h⟩
  obtain ⟨b,u⟩ := a
  refine ⟨b,fun x hx => ?_⟩
  have z : ¬Deep n x b := fun g => u (inevitable hx g)
  obtain ⟨M,d⟩ := Classical.not_forall.mp z
  exact ⟨M,fun t k l r f => d ⟨t,k,l,r,f⟩⟩

theorem impossible (n : Nat) :
    ¬∃f : Bool → Row,∀b,Tail (f b) ∧ Deep n (f b) b := by
  rintro ⟨f,h⟩
  exact conflict (h false).1 (h true).1 (h false).2 (h true).2

end Rule30.DoubleRelay.Bobbin.Track.Post.Pure
