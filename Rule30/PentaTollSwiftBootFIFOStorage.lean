import Rule30.PentaTollSwiftBootFIFOTrial

/-! A two-element queue separates the visible head from the bit
waiting behind it. Whenever the common second bit is read the
entire row through site 220 agrees for the two initial operands.
Recovering the first bit on the following sweep forces its memory
route through a site strictly beyond 220. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.FIFO
open EyeLatch (Trail)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1000000

def raw (b : Bool) (w : List Bool) := (rig false).row (b::w)
def Paired (w : List Bool) (c : Bool) (n : Nat) :=
  ∀b,seen (raw b w) 1=c ∧ Attached false (raw b w) 2 n
def PairTest (w : List Bool) (c : Bool) (n : Nat) :=
  ∀b,seen (trial false (n+1) b w) 1=c ∧ Check false b w 2 n

theorem pair_iff (w : List Bool) (c : Bool) (n : Nat) : PairTest w c n ↔ Paired w c n := by
  simp only [PairTest,Paired,raw,finite false (n+1) _ _ 1 (by omega),check_iff]

theorem isolated (w : List Bool) (i : Int) : raw false w i≠raw true w i ↔ i=220 := by
  rw [raw,raw,installed,installed,Attach.encode,Attach.encode,Attach.row,Attach.row]
  split
  · simp;omega
  exact Loop.isolated w i

variable {w : List Bool} {c : Bool} {n : Nat}

theorem Paired.read (h : Paired w c n) (b : Bool) (j : Nat) (l : j≤n+1) :
    seen (raw b w) j=if j%2=0 then b else c := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    match j with
    | 0 => exact start false b w
    | 1 => exact (h b).1
    | j+2 =>
      have a := ((criterion (armed false b w) 2 n).mp (h b).2) j (by omega)
      rw [show 2+j=j+2 by omega,show j/width false=j by simp [width]] at a
      rw [show (j+2)%2=j%2 by omega]
      exact a.trans (ih j (by omega) (by omega))

theorem Paired.lamp (h : Paired w c n) (b : Bool) (j : Nat) (l : j≤n+1) :
    run (raw b w) (69889+417222*j) (-1)=if j%2=0 then b else c :=
  (taps (armed false b w) j).2.2.trans (h.read b j l)

theorem Paired.shared (h : Paired w c n) (j : Nat) (l : j≤n+1) (e : j%2=1)
    (i : Int) (r : i≤220) :
    run (raw false w) (417222*j) i=run (raw true w) (417222*j) i := by
  by_cases a : i<220
  · exact western false false true w w j j i a
  rw [show i=220 by omega]
  exact (h.read false j l).trans (by rw [if_neg (by omega)];exact
    (show seen (raw true w) j=c by rw [h.read true j l,if_neg (by omega)]).symm)

theorem Paired.storage (h : Paired w c n) (j : Nat) (l : j≤n) (e : j%2=1) :
    let x := raw false w
    let y := raw true w
    let t := 417222*j
    ∃z : Int,221≤z ∧ z≤417442 ∧ Trail x y 220 t z ∧
      Trail (run x t) (run y t) z 417222 220 := by
  have d : seen (raw false w) (j+1)≠seen (raw true w) (j+1) := by
    rw [h.read false _ (by omega),h.read true _ (by omega),if_pos (by omega),if_pos (by omega)]
    decide
  rw [seen,seen,Nat.mul_succ,run_add,run_add] at d
  obtain ⟨z,k,a⟩ := EyeLatch.follows d
  obtain ⟨i,g,r⟩ := EyeLatch.follows k
  obtain rfl := (isolated w i).mp g
  have u : ¬z≤220 := fun v => k (h.shared j (by omega) e z v)
  have := EyeLatch.bounds a
  exact ⟨z,by omega,by omega,r,a⟩

end Rule30.Penta.Toll.Swift.Hold.Boot.FIFO
