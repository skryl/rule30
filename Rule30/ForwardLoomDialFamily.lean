import Rule30.ForwardLoomDialWriter

/-! All prescribed raw inputs share a calibration. The positive
sample is a real first mark. The silent inputs have unbounded
source orbits and no alarm at any ordinary time. -/
namespace Rule30.SparseTag.Ratio.Dial
open ForwardLoom
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue (launch)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open Rotor.Front.Pair.Compass.Ring.Peak.Color (regular)
open Scale (detector)
open Focus.Path (state elapsed)

def Word (n : Nat) (w : Bits) :=
  w=raw n true ∨ ∃m,m≤2*(n+1) ∧ w=silent n m

variable (n : Nat) {w : Bits}

theorem sizeOf (h : Word n w) : w.length=size n := by
  rcases h with h|⟨m,e,h⟩
  · rw [h,Ratio.length]
  rw [h,length n m e]

theorem correct (h : Word n w) :
    detector.eventually (code.row w) ↔ Reaches (CTS.initial program w) := by
  rw [encoded n _ (sizeOf n h),result]
  rcases h with h|⟨m,e,h⟩
  · rw [h,on,source]
  rw [h,off n e]
  exact iff_of_false Bool.false_ne_true (no n m)

theorem initial (h : Word n w) :
    let c := clock n (launch 0 w)
    code.row w=c.x ∧ c.E=launch 0 w ∧ c.Loaded program ∧
    (ref n).parse (view n c.x) 0 w=true ∧
    (detector.eventually c.x ↔ ∃j,c.RawReport
      (Rotor.Front.Pair.Compass.Queue.Fast.shape program) 3 j 0) := by
  have g : code.row w=(clock n (launch 0 w)).x :=
    (encoded n w (sizeOf n h)).trans (actual n _).1.symm
  refine ⟨g,rfl,loaded n _,?_,?_⟩
  · rw [(actual n _).1]
    exact (original n w w (Nat.le_of_eq (sizeOf n h))).mpr rfl
  rw [←g,correct n h]
  exact (clock n _).rawObserver (p:=target) (w:=w) (loaded n _) rfl

theorem inseparable {L : Bits → Prop} (d : Nat)
    (h : ∀m,2^d∣m+1 → ∀v,Word m v → (L v ↔ detector.eventually (code.row v))) :
    ¬regular L := by
  apply nonregular (2^d) (Nat.two_pow_pos _)
  intro m l b
  have a : Word m (raw m b) := by
    cases b
    · exact .inr ⟨_,Nat.le_refl _,(terminal m).symm⟩
    exact .inl rfl
  rw [h m l _ a,correct m a,source]

theorem firstMark :
    let c := clock n (entry n)
    let s := station n
    let e := age n
    let x := atStep n (index n)
    c.parse (c.row e) (address n) x.tape=true ∧
    Couple.Path target (raw n true) (index n) ∧ Mark x ∧
    s.ticks=atTime n (index n) ∧
    head n (index n)+↑s.ticks=s.point ∧
    run c.x s.ticks s.point=true ∧
    (∀z,edit n (entry n) z≠run c.x s.ticks z ↔ z=s.point) ∧
    detector.eventually c.x ∧ ¬detector.eventually (edit n (entry n)) := by
  have t := (actual n (entry n)).1
  refine ⟨?_,path n,marked n,?_,(actual n _).2,?_,?_,?_,?_⟩
  · have e := date n (Nat.le_refl (index n))
    rw [ageAt,←ageEq] at e
    exact ((clock n (entry n)).parsed e ..).mpr ⟨rfl,rfl⟩
  · rw [atTime,ageAt,←ageEq,period,duration]
  · rw [t,pin,entry,on]
  · rw [t]
    exact (station n).changed (rate n*entry n)
  · rw [t,result,entry,on]
  rw [intervention,entry,on]
  decide

end Rule30.SparseTag.Ratio.Dial
