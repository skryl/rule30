import Rule30.TagRelayApexBeaconFrame

/-! Self-synchronizing phase five on a single unbounded orbit. Both sparse and consecutive tests are exact at every ordinary tick even if the spin counts and landing maps vary at every turn. -/
namespace Rule30.TagRelay.Apex.Beacon
open HiddenTile.Holly.Home.Sixteen (Nibble Ready span code)
open Fixed (tone baseline)
set_option Elab.async false

open Stream (Program clock state tape input)

def regular (wide : Bool) (p : Program) := ∀n,Fits wide (p n)

variable {x : Row} {p : Program} {i : Nibble} {wide : Bool}

theorem frame (g : Ready x (Stream.tape p 0) i) (h : regular wide p) (n : Nat) :
    Frame wide (run x (clock p n)) (p n).cost (state p i n) := by
  have r := Stream.resume g n
  exact h n (y:=Stream.tape p (n+1)) ⟨r.base.trans (Stream.installed p n),r.word⟩

theorem partition (p : Program) (t : Nat) :
    ∃n,clock p n≤t ∧ t<clock p (n+1) := by
  induction t with
  | zero =>
    refine ⟨0,Nat.le_refl _,?_⟩
    rw [clock]
    have := (p 0).positive
    omega
  | succ t ih =>
    obtain ⟨n,l,u⟩ := ih
    by_cases z : t+1<clock p (n+1)
    · exact ⟨n,by omega,z⟩
    refine ⟨n+1,by omega,?_⟩
    rw [clock]
    have := (p (n+1)).positive
    omega

theorem within (g : Ready x (Stream.tape p 0) i) (h : regular wide p) (dense : Bool)
    (n t : Nat) (l : t<(p n).cost) :
    found wide dense x (clock p n+t) ↔ state p i n=5 ∧ t=2109 := by
  have b := (frame g h (n+1)).blank
  rw [clock,run_add] at b
  rw [shift]
  exact (frame g h n).exact b _ l

theorem stream (g : Ready x (Stream.tape p 0) i) (h : regular wide p) (dense : Bool)
    (t : Nat) :
    found wide dense x t ↔ ∃n,t=clock p n+2109 ∧ state p i n=5 := by
  constructor
  · intro v
    obtain ⟨n,l,u⟩ := partition p t
    rw [clock] at u
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le l
    obtain ⟨z,rfl⟩ := (within g h dense n s (by omega)).mp v
    exact ⟨n,rfl,z⟩
  rintro ⟨n,rfl,s⟩
  exact (within g h dense n 2109 (frame g h n).length).mpr ⟨s,rfl⟩

theorem execute (h : regular wide p) (dense : Bool) (i : Nibble) (t : Nat) :
    found wide dense (input p i) t ↔ ∃n,t=clock p n+2109 ∧ state p i n=5 :=
  stream (HiddenTile.Holly.Home.Sixteen.placed _ _) h dense t

end Rule30.TagRelay.Apex.Beacon
