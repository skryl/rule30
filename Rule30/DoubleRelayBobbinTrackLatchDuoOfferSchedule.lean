import Rule30.DoubleRelayBobbinTrackLatchDuoOfferFirst

/-! There is no bound on the gaps between designated visits. The
installer only copies the two bits of each input, complementing the
first. All skipped slots remain the unmodified Flare period. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Duo.Offer
open Rotor.Front.Pair.Compass.Queue.Flare
open Center (word_bit)
open Center.Reverse (short)
open Center.Reverse renaming word → wrd
set_option Elab.async false

def Increasing (f : Nat → Nat) := ∀j k,j<k → f j<f k

def place (f : Nat → Nat) (p : Inputs) (k : Nat) : Nat → Bool × Bool
  | 0 => (true,true)
  | n+1 => if f n=k then p n else place f p k n

def prepare (f : Nat → Nat) (p : Inputs) : Inputs := fun k=>place f p k (k+1)

def layout (f : Nat → Nat) (p : Inputs) := line (prepare f p)
def tick (f : Nat → Nat) (n : Nat) := 11+286*f n

variable {f : Nat → Nat} {p : Inputs} {j k : Nat}

theorem Increasing.bound (h : Increasing f) (n : Nat) : n≤f n := by
  induction n with
  | zero => omega
  | succ n ih => have := h n (n+1) (by omega); omega

theorem Increasing.unique (h : Increasing f) (e : f j=f k) : j=k := by
  rcases Nat.lt_trichotomy j k with l|l|l
  · have := h j k l;omega
  · exact l
  have := h k j l;omega

theorem Increasing.at_slot (h : Increasing f) (p : Inputs) (j : Nat) :
    prepare f p (f j)=p j := by
  have e : ∀n,j<n → place f p (f j) n=p j := by
    intro n
    induction n with
    | zero => omega
    | succ n ih =>
      intro l
      rw [place]
      by_cases a : n=j
      · rw [a,if_pos rfl]
      rw [if_neg (fun z=>a (h.unique z))]
      exact ih (by omega)
  exact e _ (Nat.lt_succ_of_le (h.bound j))

theorem spare (s : ∀j,f j≠k) (p : Inputs) : prepare f p k=(true,true) := by
  have e : ∀n,place f p k n=(true,true) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [place,if_neg (s n),ih]
  exact e _

theorem Increasing.preserved (h : Increasing f) (p : Inputs) (j : Nat) :
    layout f p (address (f j))=(!(p j).1) ∧ layout f p (address (f j)+1)=(p j).2 := by
  have z := cells (prepare f p) (f j)
  rwa [h.at_slot] at z

theorem Increasing.lookup (h : Increasing f) (p : Inputs) (j : Nat) :
    go (prepare f p) (f j)=go p j := by rw [go,go,h.at_slot]

theorem Increasing.locate (h : Increasing f) (r : go (prepare f p) k=false) :
    ∃j,f j=k ∧ go p j=false := by
  by_cases z : ∃j,f j=k
  · obtain ⟨j,rfl⟩ := z
    rw [h.lookup] at r
    exact ⟨_,rfl,r⟩
  rw [go,spare (k:=k) (f:=f) (fun i a=>z ⟨i,a⟩)] at r
  contradiction

theorem Increasing.before (h : Increasing f) : prior (prepare f p) (f j) ↔ prior p j := by
  constructor
  · intro a i l
    rw [←h.lookup]
    exact a _ (h i j l)
  intro a i l
  cases r : go (prepare f p) i
  · obtain ⟨k,b,e⟩ := h.locate r
    have z : k<j := by
      rcases Nat.lt_trichotomy k j with s|s|s
      · exact s
      · subst k;omega
      have := h j k s
      omega
    exact False.elim (Bool.false_ne_true (e.symm.trans (a k z)))
  rfl

theorem Increasing.reached (h : Increasing f) (r : prior p j) :
    Free (run (layout f p) (tick f j)) ∧
    run (layout f p) (tick f j) 17=(!go p j) := by
  have z := visit (h.before.mpr r)
  rwa [h.lookup] at z

theorem Increasing.failure (h : Increasing f) :
    Failed (prepare f p) k ↔ ∃j,f j=k ∧ Failed p j := by
  constructor
  · rintro ⟨e,r⟩
    obtain ⟨j,rfl,l⟩ := h.locate r
    exact ⟨j,rfl,h.before.mp e,l⟩
  rintro ⟨j,rfl,e,l⟩
  exact ⟨h.before.mpr e,(h.lookup p j).trans l⟩

theorem Increasing.offers (h : Increasing f) (p : Inputs) (n : Nat) :
    Decision (layout f p) n ↔ ∃j,Failed p j ∧ 11*n=tick f j := by
  rw [layout,decision]
  constructor
  · rintro ⟨k,e,rfl⟩
    obtain ⟨j,rfl,a⟩ := h.failure.mp e
    exact ⟨j,a,by unfold index tick;omega⟩
  rintro ⟨j,q,e⟩
  exact ⟨f j,h.failure.mpr ⟨j,rfl,q⟩,by unfold index tick at *;omega⟩

theorem Increasing.station (h : Increasing f) (p : Inputs) (t : Nat) :
    Column.Heartbeat.breaks (layout f p) t ↔ ∃j,Failed p j ∧ t=tick f j+28 := by
  rw [layout,report]
  constructor
  · rintro ⟨k,e,rfl⟩
    obtain ⟨j,rfl,a⟩ := h.failure.mp e
    exact ⟨j,a,by unfold tick;omega⟩
  rintro ⟨j,q,e⟩
  exact ⟨f j,h.failure.mpr ⟨j,rfl,q⟩,by unfold tick at e;omega⟩

def doubling (n : Nat) := 2^n

theorem grows : Increasing doubling := by
  intro a b h
  have q := Nat.pow_le_pow_right (by decide : 0<2) h
  rw [Nat.pow_succ] at q
  have := Nat.two_pow_pos a
  unfold doubling
  omega

theorem unbounded (n : Nat) : tick doubling (n+1)-tick doubling n=286*2^n := by
  unfold tick doubling
  rw [Nat.pow_succ]
  omega

end Rule30.DoubleRelay.Bobbin.Track.Latch.Duo.Offer
