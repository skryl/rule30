import Rule30.TrackChimeDrumRescue

/-! A finite auxiliary state at each site. Column d supplies the
reference voltage. A fresh cell at d+n starts at ordinary tick n.
Ages u in that column lie on the ray d-u. The previous tick at
the same site is (n,u-1). The previous tick one site west is
(n-1,u). The auxiliary layer does not modify Rule 30. -/
namespace Rule30.TrackChime.Sieve
set_option Elab.async false
set_option maxHeartbeats 300000

variable (x : Row) (d : Int) (n u : Nat)

def raw := run x (n+u) (d+↑n)
def diff := raw x d n u ^^ run x u d

def live (n : Nat) : Nat → Bool
  | 0 => true
  | u+1 => live n u && !diff x d n u

def loss := live x d n u && diff x d n u

def marked : Nat → Nat → Bool
  | 0,_ => false
  | n+1,u => marked n u || loss x d n u

def tag (n : Nat) : Nat → Fin 3
  | 0 => 0
  | u+1 => if marked x d n u then tag n u+1 else tag n u

structure Flag where
  guide : Bool
  seen : Bool
  active : Bool
  label : Fin 3
  sample : Bool
  deriving DecidableEq

def state : Flag :=
  ⟨run x u d,marked x d n u,live x d n u,tag x d n u,raw x d n u⟩

def Flag.expired (f : Flag) := f.active && (f.sample ^^ f.guide)
def Flag.passes (f : Flag) := f.active && !(f.sample ^^ f.guide)
def Flag.sent (f : Flag) := if f.seen then f.label+1 else f.label
def Flag.record (f : Flag) := f.seen || f.expired

def cross (west here : Flag) (b : Bool) : Flag :=
  ⟨west.guide,west.record,here.passes,here.sent,b⟩

def enter (west : Flag) (b : Bool) : Flag :=
  ⟨west.guide,west.record,true,0,b⟩

theorem localStep :
    state x d (n+1) (u+1)=
      cross (state x d n (u+1)) (state x d (n+1) u) (raw x d (n+1) (u+1)) := rfl

theorem frontier :
    state x d (n+1) 0=enter (state x d n 0) (raw x d (n+1) 0) := rfl

theorem reference :
    state x d 0 u=⟨run x u d,false,true,0,run x u d⟩ := by
  induction u with
  | zero => simp [state,raw,marked,live,tag]
  | succ u ih =>
    have b := congrArg Flag.active ih
    have g := congrArg Flag.label ih
    change live x d 0 u=true at b
    change tag x d 0 u=0 at g
    simp [state,raw,marked,live,tag,b,g,diff]

theorem stop : (state x d n u).expired=loss x d n u := rfl

theorem untouched :
    live x d n u=true ↔ ∀r,r<u → diff x d n r=false := by
  induction u with
  | zero => simp [live]
  | succ u ih =>
    simp only [live,Bool.and_eq_true,Bool.not_eq_true',ih]
    constructor
    · rintro ⟨p,q⟩ r l
      by_cases h : r=u
      · rwa [h]
      exact p r (by omega)
    intro p
    exact ⟨fun r l => p r (by omega),p u (by omega)⟩

theorem history :
    marked x d n u=true ↔ ∃k,k<n ∧ loss x d k u=true := by
  induction n with
  | zero => simp [marked]
  | succ n ih =>
    rw [marked,Bool.or_eq_true,ih]
    constructor
    · rintro (⟨k,l,m⟩|e)
      · exact ⟨k,by omega,m⟩
      exact ⟨n,by omega,e⟩
    rintro ⟨k,l,m⟩
    by_cases h : k=n
    · subst k;exact .inr m
    exact .inl ⟨k,by omega,m⟩

theorem noZero : loss x d 0 u=false := by simp [loss,diff,raw]

end Rule30.TrackChime.Sieve
