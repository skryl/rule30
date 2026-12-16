import Rule30.DoubleRelayBobbinEdgeGap

/-! No phase information is needed on the command-head stream. The
short and long gaps alone locate each decision and its child return.
Authenticating the physical command openings is still external. -/
namespace Rule30.DoubleRelay.Bobbin.Eight.Edge
set_option Elab.async false

def Short (x : Nat → Bool) (t : Nat) := ∃a r,Gap x a r ∧ r≤2 ∧ a+r=t
def Long (x : Nat → Bool) (u : Nat) := ∃a,Gap x a 9 ∧ a+8=u
def Event (x : Nat → Bool) (t u : Nat) :=
  Short x t ∧ Long x u ∧ t<u ∧ ∀v,t<v → v<u → ¬Long x v

variable {n : Nat} {x : Nat → Bool}

theorem short (h : 0<n) (g : Trace n x) (t : Nat) : Short x t ↔ Rise x t := by
  rw [rising h g]
  constructor
  · rintro ⟨a,r,e,l,rfl⟩
    obtain ⟨k,b,_⟩ := identify h g _ _ e
    exact ⟨k,b.mp l⟩
  rintro ⟨k,rfl⟩
  let m := value grow n k
  have a : 0<m := positive _ _ h
  have e : ∃d,d<16*m ∧ 16*m≤d+2 ∧ Hit m d := by
    by_cases u : m%2=0
    · exact ⟨16*m-1,by omega,by omega,by unfold Hit;omega⟩
    exact ⟨16*m-2,by omega,by omega,by unfold Hit;omega⟩
  obtain ⟨d,l,q,f⟩ := e
  obtain ⟨r,y,p⟩ := schedule h g k d l ((pattern g k d l).mpr f)
  have b : d+r≤16*m := p.bound
  have c : r≤2 := by omega
  exact ⟨_,_,y,c,by rw [clock,Nat.add_assoc,p.near.mp c]⟩

theorem long (h : 0<n) (g : Trace n x) (u : Nat) : Long x u ↔ Fall x u := by
  rw [falling h g]
  constructor
  · rintro ⟨a,e,rfl⟩
    obtain ⟨k,_,b⟩ := identify h g _ _ e
    exact ⟨k,b.mp rfl⟩
  rintro ⟨k,rfl⟩
  have a := positive n k h
  have l : 8*value grow n k-8<16*value grow n k := by omega
  obtain ⟨r,y,p⟩ := schedule h g k (8*value grow n k-8) l
    ((pattern g k _ l).mpr (by unfold Hit;omega))
  have e := p.far.mpr (by omega)
  subst r
  exact ⟨_,y,by rw [middle];omega⟩

theorem sync (h : 0<n) (g : Trace n x) (t u : Nat) :
    Event x t u ↔ Edges x t u := by
  simp only [Event,Edges,short h g,long h g]

theorem complete (h : 0<n) (g : Trace n x) (t u : Nat) :
    Event x t u ↔ ∃k,t=clock grow n (k+1) ∧ u=middle n (k+1) := by
  rw [sync h g,edges h g]

theorem report (h : 0<n) (g : Trace n x) (t u : Nat) (e : Event x t u) :
    x (t-2)=x (shared x t u) ∧
    Reads n (t-2) (x (t-2)) (input 2) ∧ Reads n (shared x t u) (x (t-2)) W :=
  verified h g _ _ ((sync h g _ _).mp e)

theorem branch (h : 0<n) (g : Trace n x) (k : Nat) :
    let t := clock grow n (k+1)
    let u := middle n (k+1)
    Event x t u ∧ x (t-2)=decision grow n k ∧ x (shared x t u)=decision grow n k :=
  ⟨(complete h g _ _).mpr ⟨_,rfl,rfl⟩,(times h g k).2.2⟩

end Rule30.DoubleRelay.Bobbin.Eight.Edge
