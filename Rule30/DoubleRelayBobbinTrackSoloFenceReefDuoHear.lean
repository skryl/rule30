import Rule30.DoubleRelayBobbinTrackSoloFenceReefDuoRoute

/-! One identical column test per packet. Its reports, in ordinary chronological order, are exactly the digits of the first generated tape. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Reef
set_option Elab.async false

namespace Duo
variable {x : Row} {a : Int} {n i t u j k : Nat}

theorem FirstLow.compare (h : FirstLow x a t) (g : FirstLow x a u) : ¬t<u := by
  intro l
  have z := h.positive
  apply g.earlier (t-1) (by omega)
  rw [show t-1+1=t by omega]
  exact ⟨h.previous,h.now⟩

theorem FirstLow.unique (h : FirstLow x a t) (g : FirstLow x a u) : t=u := by
  have := h.compare g
  have := g.compare h
  omega

/-- A one-shot detector, the same on every column. It needs the
last bit until it sees 00, then counts twenty ticks. A high at
this point opens exactly one further sample two ticks later. -/
def Reports (x : Row) (a : Int) (t : Nat) (b : Bool) :=
  ∃s,FirstLow x a s ∧ run x t a=b ∧
    (t=s+20 ∨ t=s+22 ∧ run x (s+20) a=true)

def time (n i j : Nat) := arrival n i+20+2*j

theorem exact (p : Data) (e : i<n) (t : Nat) (b : Bool) :
    Reports (board p n) (detector n i) t b ↔
    ∃j<(msg p i).length,t=time n i j ∧ (msg p i)[j]?=some b := by
  have g := starts p e
  obtain ⟨a,h⟩ := signals p e
  constructor
  · rintro ⟨s,r,l,y⟩
    rw [r.unique g] at y
    rcases y with rfl|⟨rfl,u⟩
    · rw [a] at l
      refine ⟨0,by rw [sizeMsg];omega,rfl,?_⟩
      rw [←l,msg]
      cases (p i).1 <;> rfl
    rw [a] at u
    rw [h,u,Bool.true_and] at l
    refine ⟨1,by rw [sizeMsg,u];decide,by unfold time;omega,?_⟩
    rw [msg,u,l];rfl
  rintro ⟨j,w,rfl,r⟩
  refine ⟨_,g,?_⟩
  rw [sizeMsg] at w
  rw [msg] at r
  cases f : (p i).1 <;> rw [f] at w r
  · have z : j=0 := by simp at w;omega
    subst j
    rw [time,Nat.mul_zero,Nat.add_zero,a,f]
    simp [parse] at r
    exact ⟨r.symm,Or.inl rfl⟩
  rcases (show j=0 ∨ j=1 by simp at w;omega) with rfl|rfl
  · rw [time,Nat.mul_zero,Nat.add_zero,a,f]
    simp [parse] at r
    exact ⟨r.symm,Or.inl rfl⟩
  rw [time,show arrival n i+20+2*1=arrival n i+22 by omega,h,a,f,Bool.true_and]
  simp [parse] at r
  exact ⟨r,Or.inr ⟨rfl,rfl⟩⟩

/-- One physical execution of the source and delivery of its results.
Addresses certify the FIFO positions. They do not enter Reports. -/
theorem routed (p : Data) (e : i<n) :
    let x := board p n
    incoming x n i=cmd p i ∧ outgoing x n i=delivered x n i ∧
    3*i+(current p n i).length=rank p n i ∧
    (∀j<3,(lineAt (input p n) (3*i+j)).head?=(incoming x n i)[j]?) ∧
    (∀j<(outgoing x n i).length,∃b,Reports x (detector n i) (time n i j) b ∧
      (lineAt (input p n) (rank p n i+j)).head?=some b ∧
      (outgoing x n i)[j]?=some b) := by
  dsimp only
  rw [read p e,write p e,receive p e]
  refine ⟨rfl,rfl,address p e,fun _ l => original p e l,?_⟩
  intro j l
  have z := List.getElem?_eq_getElem l
  exact ⟨_,(exact p e _ _).mpr ⟨j,l,rfl,z⟩,(appended p e l).trans z,z⟩

/-- Every head in the whole variable-length interval has a raw
delivery and there are no unassigned holes. -/
theorem complete (p : Data) (n : Nat) {a : Nat} (l : 3*n≤a)
    (r : a<4*n+amount p n) :
    ∃i<n,∃j<(msg p i).length,∃b,a=rank p n i+j ∧
      Reports (board p n) (detector n i) (time n i j) b ∧
      (lineAt (input p n) a).head?=some b := by
  obtain ⟨i,e,j,u,g⟩ := coverage p n l r
  have h := (routed p e).2.2.2.2
  rw [write p e] at h
  obtain ⟨b,f,m,_⟩ := h j u
  exact ⟨i,e,j,u,b,g,f,g.symm ▸ m⟩

/-- Physical chronology has the same strict order as the source
for different packets, even for a two-digit first packet. -/
theorem ordered (p : Data) (n : Nat) (e : i<k) (l : j<(msg p i).length) (b : Nat) :
    time n i j<time n k b ∧ rank p n i+j<rank p n k+b := by
  have := apart p n e l
  rw [sizeMsg] at l
  unfold time arrival opening
  cases f : (p i).1 <;> simp [f] at l <;> omega

end Duo

end Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Reef
