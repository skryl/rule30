import Rule30.BobbinLanesTable

/-!
On every ordinary preparation the fixed detector searches a
single instruction lane. Its report delay is exactly two complete
turns after the first interrupt, followed by the common 965 ticks.
-/
namespace Rule30.ForwardLoom.Bobbin.Lanes
open HiddenTile.Holly
open HiddenTile.Holly.Home
open HiddenTile.Holly.Home.Four
open HiddenTile.Holly.Home.Four.Station
set_option Elab.async false
set_option maxRecDepth 5500
set_option maxHeartbeats 550000

variable {x : Row} {p : Program} {n : Nat} {i : Value}

theorem atTick (g : Station.Ready x p n i) (t : Nat) :
    detector.fires (run x t) ↔ ∃ k,t=anchor k ∧ Over p n i k := by
  simp only [g.spatial,classify]

theorem vertical (g : Station.Ready x p n i) (t : Nat) :
    found x t ↔ ∃ k,t=anchor k ∧ Over p n i k := by
  simp only [g.vertical,classify]

theorem first (g : Station.Ready x p n i) (v : Viable i) {j : Nat}
    (u : Clear p n i j) (h : Hit p n i j) (t : Nat) :
    detector.fires (run x t) ↔ ∃ r,t=anchor (j+2+r) := by
  rw [atTick g]
  simp only [Over,v,v.1,v.2,false_and,false_or,true_and]
  constructor
  · rintro ⟨k,e,a,q,d⟩
    have l : j≤a := by
      apply Decidable.byContradiction
      intro b
      exact u a (by omega) d
    exact ⟨k-(j+2),by rw [Nat.add_sub_of_le (by omega)];exact e⟩
  rintro ⟨r,e⟩
  exact ⟨_,e,j,by omega,h⟩

theorem eventually (g : Station.Ready x p n i) :
    detector.eventually x ↔ ¬Viable i ∨ ∃ j,Hit p n i j := by
  constructor
  · rintro ⟨t,s⟩
    obtain ⟨k,_,a⟩ := (atTick g _).mp s
    rcases a with d|⟨d,_⟩|⟨_,j,_,h⟩
    · exact .inl fun v => v.2 d
    · exact .inl fun v => v.1 d
    exact .inr ⟨_,h⟩
  intro u
  by_cases v : Viable i
  · obtain ⟨j,h⟩ := u.resolve_left (by exact fun e => e v)
    exact ⟨anchor (j+2),(atTick g _).mpr ⟨_,rfl,.inr (.inr ⟨v,j,by omega,h⟩)⟩⟩
  have d : i=2 ∨ i=4 := by
    by_cases q : i=2
    · exact .inl q
    exact .inr (Decidable.byContradiction fun h => v ⟨q,h⟩)
  refine ⟨anchor 1,(atTick g _).mpr ⟨_,rfl,?_⟩⟩
  rcases d with h|h
  · exact .inr (.inl ⟨h,by decide⟩)
  exact .inl h

theorem lane {k : Nat} (h : 0<k) :
    Hit p n i k ↔ (offset i+k)%3=0 ∧ p (n+k)=true := by
  unfold Hit nominal
  rw [if_neg (by omega)]
  by_cases d : (offset i+k)%3=0
  · simp [slot,d,Interrupt]
  unfold slot
  rw [if_neg d]
  split <;> simp [d,Interrupt]

theorem zero :
    Hit p n i 0 ↔ i=0 ∧ p n=true ∨ i=5 ∧ p n=false := by
  simp [Hit,nominal,Interrupt]

theorem live (g : Station.Ready x p n i) (h : ¬detector.eventually x) (k : Nat) :
    state (maps p) n i k=nominal i k := by
  rw [eventually g] at h
  have v : Viable i := Decidable.byContradiction fun q => h (.inl q)
  exact clean v (fun j _ d => h (.inr ⟨j,d⟩))

theorem periodic (g : Station.Ready x p n i) (h : ¬detector.eventually x)
    (k : Nat) (l : 0<k) :
    state (maps p) n i (k+3)=state (maps p) n i k := by
  rw [live g h,live g h,nominal,nominal,if_neg (by omega),if_neg (by omega),
    slot,slot,show (offset i+(k+3))%3=(offset i+k)%3 by omega]

end Rule30.ForwardLoom.Bobbin.Lanes
