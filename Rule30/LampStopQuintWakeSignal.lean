import Rule30.LampStopQuintWakeStation

/-!
A finite patch, the same period-60 background on both sides, a
stationary first 101 and a simultaneous count readout. Without the
patch the same detector stays quiet at every tick.
-/
namespace Rule30.LampStop.Quint.Wake
open Grid.Revisit.ClockRail
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option maxRecDepth 15000

def board (m : Nat) (b : Bool) (i : Index) := place (60*m) b i (stock 0)

theorem loaded (m : Nat) (b : Bool) (i : Index) : Live (board m b i) (60*m) b i :=
  placed _ _ _ _

theorem stock_shift (m : Nat) : stock (60*m)=stock 0 := by
  funext z
  unfold stock
  congr 1;omega

theorem exterior (m : Nat) (b : Bool) (i : Index) (z : Int)
    (a : z<60*m ∨ 60*m+size b i≤z) : board m b i z=stock 0 z := by
  unfold board place
  rw [stock_shift]
  split
  · rfl
  exact if_neg (by omega)

variable {x y : Row} {m : Nat} {b c : Bool} {i : Index}

theorem sameWest (j : Int) (e : ∀r<j,x r=y r) (t : Nat) (r : Int) (l : r+t<j) :
    run x t r=run y t r := by
  induction t generalizing r with
  | zero => exact e r (by omega)
  | succ t ih =>
    rw [run,run,step,step,ih (r-1) (by omega),ih r (by omega),ih (r+1) (by omega)]

theorem silentBeat (t : Nat) : run (stock 0) t 0=Beat.normal t := by
  let m := t+1
  have e := sameWest (x:=board m false 0) (y:=stock 0) (60*m)
    (fun r l => exterior m false 0 r (.inl l)) t 0 (by unfold m;omega)
  exact e.symm.trans ((loaded m false 0).pair.quiet (by unfold m;omega))

theorem absent (t : Nat) : ¬Beat.sees (stock 0) t := by
  simp only [Beat.sees,Beat.hit,silentBeat]
  exact Beat.silent t

/-- Sampling the row on which the three-tick event starts. -/
theorem Live.signal (h : Live x (60*m) b i) :
    Beat.sees x (180*m+4) ∧ (∀t<180*m+4,¬Beat.sees x t) ∧
    run x (180*m+4) 4=b ∧ run x (180*m+4) 69=lo i ∧
    run x (180*m+4) 352=(hi i ^^ (m%2==1)) ∧
    run x (180*m+4) 402=(b && lo i && (hi i ^^ (m%2==1))) := by
  obtain ⟨a,q,r⟩ := h.pair.first
  refine ⟨a,q,r,?_⟩
  have v : ∀b i, 407≤size b i ∧
      (layer (word b i) 4).testBit 65=lo i ∧
      (layer (word b i) 4).testBit 348=hi i ∧
      (layer (word b i) 4).testBit 398=(b && lo i && hi i) := by decide +kernel
  obtain ⟨l,e,f,g⟩ := v b (stage i (2*m))
  have z : Known _ 0 (size b (stage i (2*m))) (word b (stage i (2*m))) := h.arrival.2
  rw [run_add,←(phase i m).1,←(phase i m).2]
  exact ⟨(z.read (t:=4) (d:=69) (by decide) (by omega)).trans e,
    (z.read (t:=4) (d:=352) (by decide) (by omega)).trans f,
    (z.read (t:=4) (d:=402) (by decide) (by omega)).trans g⟩

theorem Pair.low (h : Pair x (60*m) b c) : run x (180*m+4) 69=c := by
  have e : ∀u d, 74≤span u d ∧ (layer (mark u d) 4).testBit 65=d := by decide +kernel
  obtain ⟨l,f⟩ := e b c
  have z : Known _ 0 (span b c) (mark b c) := h.arrival.2
  rw [run_add]
  exact (z.read (t:=4) (d:=69) (by decide) (by omega)).trans f

end Rule30.LampStop.Quint.Wake
