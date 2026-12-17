import Rule30.TrackLyricWestProbeConsoleCM

/-! A half-speed copy of every occupied echo meets each later
full-speed echo that can catch it. Such a meeting erases the slow
copy. Only the latest one can cross the origin after completion. -/
namespace Rule30.TrackLyric.West.Probe.Sync.Relay.Grid.Ferry
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 1500

def born (f : Nat → Pair) (D : Nat) := localBit .occupied f D
def fast (f : Nat → Pair) (D : Nat) := echo (born f D)
def slow (f : Nat → Pair) (D j : Nat) : Nat → Bool
  | 0 => born f D j 0
  | 1 => born f D j 1
  | t+2 => born f D j (t+2) || (!fast f D j (t+2) && slow f D (j+1) t)

def litAt (f : Nat → Pair) (D k : Nat) :=
  k<D ∧ record f (D-1) k≠blank

variable {f : Nat → Pair} {D j k t H : Nat}

theorem origin (f : Nat → Pair) (D j t : Nat) :
    born f D j t=true ↔ litAt f D j ∧ t=D+j := by
  rw [born,contact,flag,litAt]
  exact ⟨fun h => ⟨⟨h.1,h.2.2⟩,h.2.1⟩,fun h => ⟨h.1.1,h.2,h.1.2⟩⟩

theorem transit (f : Nat → Pair) (D j t : Nat) :
    fast f D j t=true ↔ ∃k,litAt f D k ∧ j≤k ∧ t+j=D+2*k := by
  rw [fast,reflect]
  simp only [origin]
  constructor
  · rintro ⟨d,r,e,a,l⟩
    exact ⟨_,a,by omega,by omega⟩
  rintro ⟨k,a,l,e⟩
  exact ⟨k-j,D+k,by omega,by rw [Nat.add_sub_of_le l];exact a,by omega⟩

def route (f : Nat → Pair) (D j t : Nat) :=
  ∃k,litAt f D k ∧ j≤k ∧ t+2*j=D+3*k ∧
    ∀x,j≤x → x<k → fast f D x (D+3*k-2*x)=false

theorem direct (e : born f D j t=true) : route f D j t := by
  obtain ⟨a,y⟩ := (origin ..).mp e
  exact ⟨_,a,Nat.le_refl _,by omega,fun _ _ _ => by omega⟩

theorem early (l : t≤1) : route f D j t ↔ born f D j t=true := by
  refine ⟨?_,direct⟩
  rintro ⟨k,a,b,c,_⟩
  have := a.1
  obtain rfl : k=j := by omega
  exact (origin ..).mpr ⟨a,by omega⟩

theorem link (f : Nat → Pair) (D j t : Nat) :
    route f D j (t+2) ↔
      born f D j (t+2)=true ∨ fast f D j (t+2)=false ∧ route f D (j+1) t := by
  constructor
  · rintro ⟨k,a,b,c,g⟩
    by_cases e : k=j
    · subst k; exact .inl ((origin ..).mpr ⟨a,by omega⟩)
    have y := g j (Nat.le_refl _) (by omega)
    rw [show D+3*k-2*j=t+2 by omega] at y
    exact .inr ⟨y,k,a,by omega,by omega,fun x l u => g x (by omega) u⟩
  rintro (a|⟨y,k,a,b,c,g⟩)
  · exact direct a
  refine ⟨k,a,by omega,by omega,?_⟩
  intro x l u
  by_cases e : x=j
  · rw [e,show D+3*k-2*j=t+2 by omega];exact y
  exact g x (by omega) u

theorem path (f : Nat → Pair) (D j t : Nat) :
    slow f D j t=true ↔ route f D j t := by
  match t with
  | 0 => exact (early (by decide : 0≤1)).symm
  | 1 => exact (early (by decide : 1≤1)).symm
  | t+2 =>
    rw [slow,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',link,path f D (j+1) t]

theorem selected (z : 0<H) (g : H=top (record f (D-1)) (D-1))
    (l : D+lag D≤t) : slow f D 0 t=true ↔ t=D+3*H := by
  obtain ⟨a,b,e⟩ := lastPair (record f (D-1)) (D-1)
  rw [←g] at a b e
  have m : litAt f D H := ⟨by omega,b z⟩
  have y (u : Nat) (h : litAt f D u) : u≤H := e u (by have := h.1;omega) h.2
  rw [path]
  constructor
  · rintro ⟨k,v,_,d,c⟩
    have r := y k v
    by_cases p : k=H
    · omega
    -- The final fast echo catches this slow one before it can escape.
    unfold lag at l
    let x := 3*k-2*H
    have q := c x (Nat.zero_le _) (by unfold x;omega)
    have s : fast f D x (D+3*k-2*x)=true :=
      (transit ..).mpr ⟨H,m,by unfold x;omega,by unfold x;omega⟩
    rw [q] at s;contradiction
  intro d
  refine ⟨H,m,Nat.zero_le _,by omega,?_⟩
  intro x _ u
  apply Bool.eq_false_iff.mpr
  intro r
  obtain ⟨j,v,_,c⟩ := (transit ..).mp r
  have := y j v
  omega

end Rule30.TrackLyric.West.Probe.Sync.Relay.Grid.Ferry
