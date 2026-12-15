import Rule30.TwoSixAlertRun

/-!
A concrete limit of the receiver. The Y-zero exit returns to the
same instruction forever. On its first circuit, the four-cell word
is absent through tick 37 but present at tick 38. The finite
certificate is checked against the actual encoder using the opening
of the first two stages and left permutivity.
-/
namespace Rule30.Two.Six.Chain.Alert.Limit
open Ruler Packet
open Cell (Job)

def table : Ray.Table 1 := fun q => if q.val=0 then .decY 1 0 else .halt
def beginState : Ray.State 1 := ⟨0,0,0⟩
def task : Job 1 := ⟨table,0,[1]⟩
def bits := 0x1fcca076ca4a
def trial : Row := fun i => bits.testBit (i+38).toNat

theorem never : ¬Halts (Two.step table) (Two.stopped table) beginState := by
  rintro ⟨t,h⟩
  have e : iterateSource (Two.step table) beginState t=beginState := by
    clear h
    induction t with
    | zero => rfl
    | succ t ih => exact ih
  rw [e] at h
  contradiction

private theorem high (i : Int) (l : -19≤i) : input task i=trial i := by
  by_cases r : i≤8
  · have e : ∀ k : Fin 28, (word (pair task) true false).testBit k.val=bits.testBit (k.val+19) :=
      by decide +kernel
    change row (pair task) (bus task) (size task) true false i=_
    rw [row,if_neg (by omega),face,if_pos (by omega),trial,
      show (i+38).toNat=(i+19).toNat+19 by omega]
    exact e ⟨(i+19).toNat,by omega⟩
  rw [finite _ _ (by omega),trial]
  exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : bits<2^46)
    (Nat.pow_le_pow_right (by decide) (by omega)))).symm

private theorem starts (q : Nat) (l : q<19) :
    let t := if q<3 then 21 else 13
    frame (input task) t (-38+q)=frame trial t (-38+q) := by
  have h : Ready (run (input task) 13) (-6) (bus task) (size task) := by
    rw [show 13=1+12 by decide,run_add]
    exact (Alert.ready (valid task) (actual task)).1
  have f : Has trial (-38) 80 bits := by
    intro i _
    rw [trial,show (-38+↑i+38:Int).toNat=i by omega]
  dsimp only
  split
  · have e : ∀ k : Fin 3, (Chain.word (bus task 1)).testBit (k.val+13)=
        (evolve bits 21).testBit k.val := by decide +kernel
    have a := (h.block (i:=1) (by decide)).1 (q+13) (by omega)
    have b := f.after (m:=38) 21 (by decide) q (by omega)
    refine Eq.trans ?_ (Eq.trans a ((e ⟨q,by omega⟩).trans ?_))
    · rw [frame,stage,frame,← run_add]
      apply congrArg (run (input task) 21)
      unfold addr;omega
    · rw [frame,show (-38:Int)+q+↑(21:Nat)= -38+↑(21:Nat)+↑q by omega]
      exact b
  · have e : ∀ k : Fin 16, (Chain.word (bus task 0)).testBit k.val=
        (evolve bits 13).testBit (k.val+3) := by decide +kernel
    have a := (h.block (i:=0) (by decide)).1 (q-3) (by omega)
    have b := f.after (m:=54) 13 (by decide) q (by omega)
    have k := e ⟨q-3,by omega⟩
    dsimp only at k
    rw [show q-3+3=q by omega] at k
    refine Eq.trans ?_ (Eq.trans a (k.trans ?_))
    · rw [frame,stage,show 8*0=0 by decide,Ruler.origin]
      apply congrArg (run (input task) 13)
      unfold addr;omega
    · rw [frame,show (-38:Int)+q+↑(13:Nat)= -38+↑(13:Nat)+↑q by omega]
      exact b

private theorem equal (i : Int) (l : -38≤i) : input task i=trial i := by
  induction n : (i+19).natAbs using Nat.strongRecOn generalizing i with
  | ind n ih =>
    by_cases a : -19≤i
    · exact high i a
    apply Classical.byContradiction
    intro e
    have h : Rightmost (input task) trial i := by
      refine ⟨e,?_⟩
      intro j u
      by_cases b : -19≤j
      · exact high _ b
      exact ih (j+19).natAbs (by omega) j (by omega) rfl
    let q := (i+38).toNat
    have w := starts q (by unfold q;omega)
    rw [show -38+(q:Int)=i by unfold q;omega] at w
    exact (front h _).1 w

theorem late (t : Nat) (l : t≤38) :
    detector.fires (run (input task) t) ↔ t=38 := by
  have h : Has (input task) (-38) 80 bits := by
    intro i _
    rw [equal _ (by omega),trial,show (-38+↑i+38:Int).toNat=i by omega]
  rw [observe (h.after (m:=80-2*t) t (by omega)) (k:=38-t) (by omega) (by omega)]
  exact (show ∀ t : Fin 39, result (evolve bits t.val) (38-t.val) ↔ t.val=38
    by decide +kernel) ⟨t,by omega⟩

end Rule30.Two.Six.Chain.Alert.Limit
