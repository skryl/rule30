import Rule30.CompassBellApertureSevenHarbor

/-!
A long run of high commands ending in a low can be tested
at a single instant by the western part of a fixed word.
-/
namespace Rule30.Watched.Control.Seven.Edge.Ask

def parity (i : Nat) := decide (i%2=0)
def flat (s : Row) (n : Nat) := ∀ i<n,s (-↑i)=parity i

theorem descend (s : Row) (n : Nat) :
    flat s (n+1) ↔ s 0=true ∧ flat (step s) n := by
  have flip (i : Nat) (h : ∀ j≤i,s (-↑j)=parity j) :
      step s (-↑i)=parity i ↔ s (-↑(i+1:Nat))=parity (i+1) := by
    have v : (s (-↑i) || s (-↑i+1))=true := by
      rw [h i (Nat.le_refl _),parity]
      by_cases g : i%2=0
      · simp [g]
      rw [show -↑i+1= -(↑(i-1:Nat):Int) by omega,h (i-1) (by omega),parity]
      simp [show (i-1)%2=0 by omega]
    rw [step,localRule,v,show -↑i-1= -(↑(i+1:Nat):Int) by omega]
    unfold parity
    cases s (-↑(i+1:Nat)) <;> simp <;> omega
  constructor
  · intro h
    exact ⟨by simpa [parity] using h 0 (by omega),
      fun i u => (flip i (fun j l => h j (by omega))).mpr (h _ (by omega))⟩
  rintro ⟨p,q⟩ i u
  induction i using Nat.strongRecOn with
  | ind i ih =>
    cases i with
    | zero => simpa [parity] using p
    | succ i => exact (flip i (fun j l => ih _ (by omega) (by omega))).mp (q i (by omega))

theorem vertical (s : Row) (n : Nat) :
    flat s n ↔ ∀ i<n,run s i 0=true := by
  induction n generalizing s with
  | zero => simp [flat]
  | succ n ih =>
    rw [descend,ih]
    constructor
    · rintro ⟨p,q⟩ i h
      cases i with
      | zero => exact p
      | succ i =>
        rw [show i+1=1+i by omega,run_add]
        exact q _ (by omega)
    intro h
    refine ⟨h 0 (by omega),?_⟩
    intro i u
    change run (run s 1) i 0=true
    rw [←run_add];exact h _ (by omega)

def gate (s : Row) := (∀ i<21,run s i 0=true) ∧ run s 21 0=false

theorem gateTest (s : Row) : gate s ↔ flat s 21 ∧ s (-21)=true := by
  rw [gate,←vertical]
  apply and_congr_right
  intro h
  have v := vertical s 22
  have p := (vertical s 21).mp h
  have w : run s 21 0=true ↔ s (-21)=false := by
    constructor
    · intro g
      have k : flat s 22 := v.mpr (by
        intro i l
        by_cases e : i=21
        · exact e ▸ g
        exact p _ (by omega))
      exact k 21 (by decide)
    intro g
    have k : flat s 22 := by
      intro i l
      by_cases e : i=21
      · subst i;exact g
      exact h _ (by omega)
    exact v.mp k 21 (by decide)
  cases a : run s 21 0 <;> cases b : s (-21) <;> simp_all

def site (j : Nat) :=
  if j=0 then true else if j≤21 then parity (21-j) else decide (j≠22)

def detector : Detector := ⟨-21,(List.range 25).map site,by decide⟩

theorem wordTest (s : Row) :
    detector.fires s ↔ gate s ∧ s 1=false ∧ s 2=true ∧ s 3=true := by
  have a : detector.fires s ↔ ∀ i : Nat,i<25 → s (-21+↑i)=site i := by
    constructor
    · intro h i u
      have q := h ⟨i,by simp [detector,u]⟩
      simpa only [detector,List.get_eq_getElem,List.getElem_map,List.getElem_range] using q
    intro h
    rintro ⟨i,u⟩
    simp only [detector,List.length_map,List.length_range] at u
    simpa only [detector,List.get_eq_getElem,List.getElem_map,List.getElem_range] using h i u
  rw [a,gateTest]
  constructor
  · intro h
    refine ⟨⟨?_,h 0 (by decide)⟩,h 22 (by decide),h 23 (by decide),h 24 (by decide)⟩
    intro i u
    have q := h (21-i) (by omega)
    rw [site,if_neg (by omega),if_pos (by omega),show 21-(21-i)=i by omega,
      show -21+(↑(21-i:Nat):Int)= -↑i by omega] at q
    exact q
  rintro ⟨⟨h,l⟩,q,p,v⟩ i u
  by_cases z : i=0
  · subst i;exact l
  by_cases k : i≤21
  · rw [site,if_neg z,if_pos k,show -21+↑i= -(↑(21-i:Nat):Int) by omega]
    exact h _ (by omega)
  rcases (show i=22 ∨ i=23 ∨ i=24 by omega) with rfl|rfl|rfl
  · exact q
  · exact p
  exact v

end Rule30.Watched.Control.Seven.Edge.Ask
