import Rule30.TwoSixValveArchiveLoopWire

/-!
A self-delimiting row-only experiment. The four-label table is
fixed. The initial register count is supplied by the finite row,
and neither the observer nor the transfer schedule receives it.
-/
namespace Rule30.Two.Six.Valve.Archive.Loop
open Ray.Field (Board Calibrated)
open Track (Machine Prime)
open Loader (incoming complete encoder)

def input (y : Nat) := Dual.input table (initial y)

def beginAt (u : Machine 3) : Slot := ⟨0,u⟩

def observe (x : Row) (n : Nat) :=
  ∃ k, complete (incoming x k)=true ∧
    let w := incoming x k
    let s : Board := ⟨x,16+k⟩
    ∃ u, Prime s w (Rail.source w 3) u ∧ Hit s (beginAt u) n

theorem starts (y : Nat) {u : Machine 3}
    (g : Prime (Loader.seed (input y)) (input y) (Dual.coded (Finite.initial (initial y))) u) :
    Ready (Loader.seed (input y)) (beginAt u) y := by
  have b : Dual.Reach (Loader.seed (input y)) table (initial y) 0 u := .initial g
  rw [Ready,Slot.row,beginAt,Log.after_zero]
  exact state (Loader.calibrated _) (Loader.headed _) b

theorem correct (y n : Nat) : observe (encoder.row (input y)) n ↔ n=y := by
  let w := input y
  let a := Dual.coded (Finite.initial (initial y))
  have h := Dual.coded_valid (Log.valid.initial (initial y))
  have z : Rail.key table a<+:w := List.prefix_rfl
  have read (k : Nat) : incoming (encoder.row w) k=Loader.sampled (Loader.seed w) k := by
    rw [Loader.physical];rfl
  have s : (⟨encoder.row w,16+w.length⟩ : Board)=Loader.seed w := by rw [Loader.physical];rfl
  have ro : Rail.source w 3=a := Rail.original z h
  have iff0 {u : Machine 3} (e : Prime (Loader.seed w) w a u) :
      Hit (Loader.seed w) (beginAt u) n ↔ n=y :=
    Loop.exact (Loader.calibrated _) (Loader.headed _) (starts y e) n
  change observe (encoder.row w) n ↔ _
  constructor
  · rintro ⟨k,p,f⟩
    rw [read] at p
    have b : k=w.length := (Loader.sharp h table k).mp p
    rw [b,read,Loader.whole,s] at f
    dsimp only at f
    rw [ro] at f
    obtain ⟨_,e,t⟩ := f
    exact (iff0 e).mp t
  intro x
  refine ⟨w.length,?_,?_⟩
  · rw [read];exact (Loader.sharp h table w.length).mpr rfl
  rw [read,Loader.whole,s]
  dsimp only
  rw [ro]
  obtain ⟨u,g⟩ := Track.prime (Loader.calibrated w) w a
  exact ⟨u,g,(iff0 g).mpr x⟩

theorem full (y n : Nat) (l : n≤y) :
    let w := input y
    let s := Loader.seed w
    ∃ a u v, Prime s w (Rail.source w 3) a ∧ Run s (beginAt a) n u ∧
      Round s u v ∧ sender s u=decide (n<y) ∧ output s v=decide (n=y) ∧
      (beginAt a).now+2*n≤u.now ∧ u.now<v.now := by
  let w := input y
  let s := Loader.seed w
  have h := Loader.calibrated w
  have r := Loader.headed w
  obtain ⟨a,g⟩ := Track.prime h w (Dual.coded (Finite.initial (initial y)))
  have b := starts y g
  obtain ⟨u,e⟩ := exists_run h r b l
  obtain ⟨_,m,p⟩ := e.valid h r b
  obtain ⟨v,t⟩ := round h r m
  obtain ⟨o,x,j⟩ := t.result h r m
  refine ⟨a,u,v,?_,e,t,?_,?_,p,j⟩
  · have z : Rail.key table (Dual.coded (Finite.initial (initial y)))<+:w := List.prefix_rfl
    rw [Rail.original z (Dual.coded_valid (Log.valid.initial (initial y)))]
    exact g
  · rw [prior h m];apply decide_eq_decide.mpr;omega
  rw [x.physical h o];apply decide_eq_decide.mpr;omega

end Rule30.Two.Six.Valve.Archive.Loop
