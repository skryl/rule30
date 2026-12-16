import Rule30.TagRelayDialWindow

/-! A sparse clock test. At most 178 comparisons per candidate,
including only six tests of low bits besides the launch blank.
One additional bit at the unique match reads the status. -/
namespace Rule30.TagRelay.Dial
open HiddenTile.Holly.Home
open Rotor.Front.Pair.Compass (stock bit)

def triple (x : Column) (p : Nat) :=
  x (p+390)=false ∧ x (p+431)=false ∧ x (p+440)=false

def sparse (x : Column) (p : Nat) :=
  x p=false ∧ triple x p ∧ triple x (p+17877) ∧ ∀j,j<171 → x (p+101*(j+1))=true

variable {x : Column} {s : Nat → HiddenTile.Holly.Value} {p z n d : Nat}

private theorem harmonic (u v : Nat) (l : u≠326) (r : v≠326)
    (h : u%101=v%101) : beat 0 u=beat 0 v := by
  rw [beat,beat,if_neg (by omega),if_neg (by omega),stock,stock]
  exact bit.same (by omega)

private theorem phase (d : Nat) :
    (beat 0 (d+327)=false ∧ beat 0 (d+368)=false ∧ beat 0 (d+377)=false) ↔ d%101=0 := by
  have q : ∀k : Fin 101,
      (beat 0 (k.val+327)=false ∧ beat 0 (k.val+368)=false ∧ beat 0 (k.val+377)=false) ↔
      k.val=0 := by decide +kernel
  rw [←harmonic (d%101+327) (d+327) (by omega) (by omega) (by omega),
    ←harmonic (d%101+368) (d+368) (by omega) (by omega) (by omega),
    ←harmonic (d%101+377) (d+377) (by omega) (by omega) (by omega)]
  exact q ⟨d%101,by omega⟩

private theorem three (g : Protected x) (e : (p+period-902)%period=n) (h : n≤51740) :
    triple x p ↔ n%101=0 := by
  rw [triple,g.stock (u:=n+327) (by omega) (by omega) (by unfold period at *;omega),
    g.stock (u:=n+368) (by omega) (by omega) (by unfold period at *;omega),
    g.stock (u:=n+377) (by omega) (by omega) (by unfold period at *;omega),phase]

private theorem filled (g : Protected x) (e : (p+period-902)%period=n)
    (l : 63≤n) (h : n≤52180) (r : n%101=0 ∨ n%101=49) : x p=true := by
  rw [g.stock (u:=n-63) (by omega) (by omega) (by unfold period at *;omega)]
  rcases r with a|a
  · rw [harmonic (n-63) 38 (by omega) (by decide) (by omega)];decide
  rw [harmonic (n-63) 87 (by omega) (by decide) (by omega)];decide

theorem Protected.sparseAt (g : Protected x) (p : Nat) :
    sparse x p ↔ p%period=902 := by
  let d := (p+period-902)%period
  have e : (p+period-902)%period=d := rfl
  constructor
  · rintro ⟨b,w,v,t⟩
    by_cases l : d≤51740
    · have r := (three g e l).mp w
      by_cases u : 63≤d
      · exact False.elim (Bool.false_ne_true (b.symm.trans (filled g e u (by omega) (Or.inl r))))
      unfold period at *;omega
    have u : (p+17877+period-902)%period=d+17877-period := by unfold period at *;omega
    have r := (three g u (by unfold period at *;omega)).mp v
    by_cases h : d≤52180
    · have q : d%101=49 := by unfold period at *;omega
      exact False.elim (Bool.false_ne_true (b.symm.trans (filled g e (by omega) h (Or.inr q))))
    let j := (period-d)/101-1
    have a : j<171 ∧ (p+101*(j+1))%period=902 := by unfold j period at *;omega
    exact False.elim (Bool.false_ne_true ((g.blank a.2).symm.trans (t j a.1)))
  intro h
  refine ⟨g.blank h,(three g (n:=0) ?_ (by decide)).mpr (by decide),
    (three g (n:=17877) ?_ (by decide)).mpr (by decide),?_⟩
  · unfold period at *;omega
  · unfold period at *;omega
  intro j u
  exact filled g (n:=101*(j+1)) (by unfold period at *;omega) (by omega) (by omega) (by omega)

theorem Protected.mask (g : Protected x) (z u : Nat) :
    sparse (cycle (read x z)) u ↔ (z+u)%period=902 := by
  rw [←(g.copy z).sparseAt]
  simp only [sparse,triple,Nat.add_assoc,readAt]

theorem Segment.mask (g : Segment x s d n) (l : d≤16454) (b : within d n z) (u : Nat) :
    sparse (cycle (read x z)) u ↔ (period-d+z+u)%period=902 := by
  rw [observation x l b,(g.protect l).mask]

end Rule30.TagRelay.Dial
