import Rule30.TagRelayApexBeaconLongWord

/-! One phase-five test for every variable-cost receiver with a common bound on the blind suffix. Stream and finite-program composition use the same contract. -/
namespace Rule30.TagRelay.Apex.Beacon.Long
open HiddenTile.Holly.Home.Sixteen (Nibble Ready)
open Fixed (tone baseline)
set_option Elab.async false

def Frame (m : Nat) (x : Row) (L : Nat) (i : Nibble) :=
  ∃d,2109+length m≤d+1 ∧ d<L ∧ L+5≤d+395*m ∧
    ∀t,t≤d → run x t sensor=tone i t

def Fits (m : Nat) (c : Command) :=
  ∀{x y : Row} {i : Nibble},Ready x (c.tape y) i → Frame m x c.cost i

variable {x y : Row} {r : Receiver} {n t k L m : Nat} {i : Nibble}

theorem standard (g : Ready x (route r n y) i) (l : 148≤n)
    (u : 2109+length m≤2162+9*n) (e : 2161+9*n<L) (h : L+5≤2161+9*n+395*m) :
    Frame m x L i :=
  ⟨2161+9*n,by omega,e,h,fun _ a => hears g l a⟩

theorem Frame.blank (g : Frame m x L i) : Blank x := by
  obtain ⟨d,h,_,_,a⟩ := g
  intro j l u
  have z : ∀k : Fin 423,22≤k.val → Fixed.startup.testBit k.val=false := by decide +kernel
  rw [a _ (by omega),tone,if_neg (by omega),baseline,if_pos (by omega)]
  exact z ⟨j,by omega⟩ l

theorem Frame.after (g : Frame m x L i) : 2109<L := by
  obtain ⟨_,_,_,_⟩ := g
  unfold length at *
  omega

theorem Frame.exact (g : Frame m x L i) (b : Blank (run x L))
    (dense : Bool) (l : t<L) : test m dense x t ↔ i=5 ∧ t=2109 := by
  obtain ⟨d,h,_,z,a⟩ := g
  constructor
  · intro u
    by_cases v : t+6≤d
    · exact (Fixed.unique i t).mp (front u _ _ (fun _ e => a _ (by omega)))
    exact False.elim (gap u l (by omega) b)
  rintro ⟨rfl,rfl⟩ j k _
  exact a _ (by omega)

theorem ending (g : Ready x (Selvedge.finish k) i)
    (u : 2109+length m≤13790+63*k) (h : 2918+23*k≤395*m) :
    Frame m x (Selvedge.offset k) i := by
  apply standard (r:=reader) (n:=1292+7*k) (y:=supply (carry k Fixed.lower)) g
    (by omega) (by omega) (by unfold Selvedge.offset;omega)
  unfold Selvedge.offset
  omega

theorem last (r : Ready x (Selvedge.finish k) i) (g : Frame m x (Selvedge.offset k) i)
    (dense : Bool) (t : Nat) : test m dense x t ↔ i=5 ∧ t=2109 := by
  by_cases a : t<Selvedge.offset k
  · exact g.exact (delimiter r) _ a
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt a)
  refine iff_of_false ?_ (by have := g.after;omega)
  intro u
  have z := front u Selvedge.quiet s (by intro j _;rw [Nat.add_assoc,Selvedge.last r])
  rw [absent] at z
  contradiction

end Rule30.TagRelay.Apex.Beacon.Long
