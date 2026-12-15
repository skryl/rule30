import Rule30.ForwardLoomLensLocal

/-! Every earlier command contributes its actual local head
and phase test. The last positive one sits on the release pin. -/
namespace Rule30.SparseTag.Ratio.Lens
open ForwardLoom
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue (launch)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open Focus.Path (state live elapsed reaches)
open Balance (Station)

variable (n : Nat) (b : Bool)

def ageAt (i : Nat) := elapsed program (raw n b) i
def current (i : Nat) := state program (raw n b) i
def rowAt (i : Nat) := (clock n b).row (ageAt n b i)
def site (i : Nat) := Glass.slot (clock n b) i
def atTime (i : Nat) := (clock n b).P*ageAt n b i
def atSite (i : Nat) := site n b i+↑(atTime n b i)

theorem onTime : atTime n true (index n)=(station n).ticks := by
  rw [atTime,period,ageAt,←ageEq,duration]

theorem onPin : atSite n true (index n)=(station n).point := by
  rw [atSite,onTime]
  exact (actual n true).2.1

theorem existsAt {i : Nat} (h : i≤index n) :
    live program (raw n b) i ∧ ∃d v,(current n b i).tape=d::v := by
  have g : ∀j≤index n,¬CTS.halted (current n b j) := by
    intro j l
    cases b
    · exact (perpetual n j).1
    rcases Nat.lt_or_eq_of_le l with z|z
    · exact (path n j z).1
    subst j
    unfold current
    rw [generated]
    simp [CTS.halted,atPhase,payload]
  refine ⟨fun j l => g _ (by omega),?_⟩
  cases e : (current n b i).tape with
  | nil => exact False.elim (g i h e)
  | cons d v => exact ⟨d,v,rfl⟩

theorem last (d : Bool) (v : Bits)
    (h : (current n b (index n)).tape=d::v) :
    rowAt n b (index n) (site n b (index n))=d ∧
    (lit (rowAt n b (index n)) (site n b (index n)) ↔ b=true) := by
  obtain ⟨p,e⟩ := reaches (existsAt n b (Nat.le_refl _)).1
  unfold current at h
  rw [h] at e
  have a := lastHead n b d v _ e
  refine ⟨a,?_⟩
  cases b
  · have k : d≠true := by
      intro z
      apply (perpetual n (index n)).2
      refine ⟨p.trans ((reaches (path n).live).1.symm.trans (marked n).1),?_⟩
      rw [h,z];rfl
    rw [lit]
    exact iff_of_false (fun q => k (a.symm.trans q.1)) Bool.false_ne_true
  have f := (contact n true).2
  rw [←(actual n true).1,←onPin,←onTime,atSite,ordinary] at f
  exact f

theorem readings {i : Nat} (l : i≤index n) :
    let c := clock n b
    let x := rowAt n b i
    let r := site n b i
    c.parse x (3*i) (current n b i).tape=true ∧
    (current n b i).tape.head?=some (x r) ∧
    (lit x r ↔ i=index n ∧ b=true) := by
  obtain ⟨a,d,v,g⟩ := existsAt n b l
  have e := (reaches a).2
  refine ⟨((clock n b).parsed (n:=ageAt n b i) e _ _).mpr ⟨rfl,rfl⟩,?_⟩
  rw [g,List.head?_cons]
  rcases Nat.lt_or_eq_of_le l with h|h
  · obtain ⟨u,z⟩ := prior n b h a g
    refine ⟨congrArg some u.symm,z.trans ?_⟩
    apply iff_of_false _ (fun q => Nat.ne_of_lt h q.1)
    cases b
    · exact (perpetual n i).2
    exact (path n i h).2
  subst i
  obtain ⟨u,z⟩ := last n b d v g
  exact ⟨congrArg some u.symm,by simpa using z⟩

theorem ordinaryAt {i : Nat} (l : i≤index n) :
    let x := run (start n b) (atTime n b i)
    let r := atSite n b i
    (current n b i).tape.head?=some (x r) ∧
    (lit x r ↔ i=index n ∧ b=true) := by
  dsimp only
  rw [←(actual n b).1,atSite,ordinary]
  exact (readings n b l).2

end Rule30.SparseTag.Ratio.Lens
