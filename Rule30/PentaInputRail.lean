import Rule30.PentaInputResult

/-! An external shift register with fixed delays. Index n measures
remaining ticks. Each point is an actual laboratory coordinate. -/
namespace Rule30.Penta.Slant.Difference.Input.Rail
set_option Elab.async false

def lag (b : Nat) := 434+403*b
def point (n : Nat) : Int :=
  if n≤434 then 179-↑(180*n/434) else -1-↑(18*(n-434)/403)
def entry (n : Nat) := 434≤n ∧ (n-434)%403=0
instance (n : Nat) : Decidable (entry n) := by unfold entry;infer_instance
def arrive (l : Line) (k : Nat) := 442*(l.block k+1)

abbrev Rail := Nat → Nat → Bool
def carry (z : Rail) : Rail
  | 0 => fun _ => false
  | t+1 => fun n => z (t+1) n || carry z t (n+1)
def arrivals (z : Rail) : Bits := fun t => carry z t 0
def Taps (l : Line) (a : Bits) (z : Rail) :=
  ∀ t n,z t n=true ↔ ∃ k,a k=true ∧ t=l.send k ∧ n=lag (l.block k)
def Flight (l : Line) (k t n : Nat) := l.send k≤t ∧ t+n=arrive l k

variable (l : Line) {k j n t : Nat} {a : Bits} {z : Rail}

theorem speed (n : Nat) :
    point (n+1)≤point n ∧ point n≤point (n+1)+1 := by
  unfold point
  split <;> split <;> omega

theorem width (n m : Nat) (e : point n=point m) : n≤m+22 := by
  unfold point at e
  split at e <;> split at e <;> omega

theorem terminal : point 0=179 := by decide

theorem start (b : Nat) : point (lag b)= -18*↑b-1 := by
  unfold point lag
  split <;> omega

theorem actual (b n : Nat) :
    entry n ∧ point n= -18*↑b-1 ↔ n=lag b := by
  constructor
  · rintro ⟨h,e⟩
    unfold entry at h
    unfold point at e
    unfold lag
    split at e <;> omega
  rintro rfl
  exact ⟨by unfold entry lag;omega,start _⟩

theorem dates (k : Nat) :
    point (lag (l.block k))=l.source k ∧
    l.send k+lag (l.block k)=arrive l k := by
  exact ⟨start _,by unfold Line.send lag arrive;omega⟩

theorem gap (e : j<k) : arrive l j+442≤arrive l k := by
  have := (l.train e).1
  unfold Line.send at this
  unfold arrive;omega

theorem alone (h : Flight l k t n) (g : Flight l j t n) : k=j := by
  have b : arrive l k=arrive l j := h.2.symm.trans g.2
  by_cases u : k<j
  · have := gap l u;omega
  by_cases v : j<k
  · have := gap l v;omega
  omega

theorem moves (k t n : Nat) :
    Flight l k (t+1) n ↔
      (t+1=l.send k ∧ n=lag (l.block k)) ∨ Flight l k t (n+1) := by
  have := (dates l k).2
  unfold Flight;omega

variable {l}

theorem Taps.all (h : Taps l a z) (t n : Nat) :
    carry z t n=true ↔ ∃k,a k=true ∧ Flight l k t n := by
  induction t generalizing n with
  | zero => simp [carry,Flight,Line.send]
  | succ t ih =>
    simp only [carry,Bool.or_eq_true,h _ _,ih,moves]
    constructor
    · rintro (⟨k,y,e⟩|⟨k,y,e⟩)
      · exact ⟨k,y,Or.inl e⟩
      exact ⟨k,y,Or.inr e⟩
    rintro ⟨k,y,e|e⟩
    · exact Or.inl ⟨k,y,e⟩
    exact Or.inr ⟨k,y,e⟩

theorem Taps.literal (h : Taps l a z) (f : Flight l k t n) :
    carry z t n=a k := by
  apply Bool.eq_iff_iff.mpr
  rw [h.all]
  constructor
  · rintro ⟨j,b,w⟩
    rwa [alone _ w f] at b
  exact fun b => ⟨k,b,f⟩

theorem Taps.finish (h : Taps l a z) (k : Nat) :
    arrivals z (arrive l k)=a k :=
  h.literal ⟨by have := (dates l k).2;omega,rfl⟩

theorem Taps.fresh (h : Taps l a z) (t : Nat) :
    arrivals z t=true ↔ ∃k,a k=true ∧ t=arrive l k := by
  rw [arrivals,h.all]
  constructor
  · rintro ⟨k,b,v⟩
    exact ⟨k,b,v.2⟩
  rintro ⟨k,b,rfl⟩
  exact ⟨k,b,by have := (dates l k).2;omega,rfl⟩

end Rule30.Penta.Slant.Difference.Input.Rail
