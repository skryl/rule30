import Rule30.CompassBellPortSource

/-!
A second description of the alarm on the same physical row.
Compare a fixed finite part of the installed record. Beyond it,
two stationary sites suffice for the remaining test. The sites
and observation length are selected by the current address.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Port
open Pulse (Word)
open Plan (Target)
open Ruler (frame)
open StationGap (Reads)

def cut (d : Word) (k : Nat) := tap d k+1

def matchTo (d : Word) (k : Nat) (x : Row) :=
  ∀ i, cut d k≤i → i≤0 → x i=master d i

theorem raw_profile (d : Word) (k t : Nat) :
    raw d k (frame (master d) t)=true ↔ matchTo d k (frame (master d) t) := by
  constructor
  · intro h
    obtain ⟨m,rfl⟩ := (raw_iff d k t).mp h
    intro i l _
    unfold cut at l
    have f := (carry d).right k 0 m (j:=i) (by omega)
    rwa [Nat.zero_add,Ruler.origin] at f
  intro e
  have l := under d k
  have eq (i : Int) (lo : -12≤i) (hi : i≤0) :
      frame (master d) t i=Bridge.seed i :=
    (e i (by unfold cut; omega) hi).trans (upper d i lo)
  rw [raw,Bool.and_eq_true,guard_iff,decide_eq_true_eq]
  refine ⟨(Bridge.phase _).mp ?_,fun i => ?_⟩
  · refine ⟨fun i lo hi => ?_,?_⟩
    · rw [←screenAt d _ _ (by omega),eq _ (by omega) (by omega),Bridge.edge.2 i hi]
    rw [←screenAt d _ _ (by decide),eq _ (by decide) (by decide),Bridge.edge.1]
  have u := (carry d).earlier i.isLt
  have v := under d i.val
  exact (e _ (by unfold cut; omega) (by omega)).trans (tap_zero d _)

def gap (d : Word) (k : Nat) := (-↑(margin d)-cut d k).toNat

def panel (d : Word) (k : Nat) (x : Row) :=
  ∀ i, -↑(margin d)≤i → i≤0 → (cut d k≤i → x i=master d i)

theorem split (d : Word) (k : Nat) (x : Row) :
    matchTo d k x ↔ panel d k x ∧
      (0<gap d k → Reads x (-↑(margin d)-↑(gap d k/2:Nat)) (gap d k)) := by
  have z := (bounds d).1
  have l := edge d
  constructor
  · intro h
    refine ⟨fun i _ hi lo => h i lo hi,?_⟩
    intro u
    rw [StationGap.interval]
    unfold gap at u ⊢
    refine ⟨fun i lo hi => (h i (by omega) (by omega)).trans (l.2 i hi),
      (h _ (by omega) (by omega)).trans l.1⟩
  rintro ⟨a,b⟩ i lo hi
  by_cases w : -↑(margin d)≤i
  · exact a i w hi lo
  specialize b (by unfold gap; omega)
  rw [StationGap.interval] at b
  exact (b.1 i (by unfold gap; omega) (by omega)).trans (l.2 i (by omega)).symm

theorem growing (d : Word) (n : Nat) : ∃ j, n<gap d (6*j) := by
  let j := margin d+n+1
  have h := (carry d).upper (6*j)
  have a := under d 0
  refine ⟨j,?_⟩
  unfold gap cut
  unfold j at *
  omega

end Rule30.Rotor.Front.Pair.Compass.Bell.Port
