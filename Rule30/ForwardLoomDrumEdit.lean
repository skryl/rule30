import Rule30.ForwardLoomDrumBreak

/-! In a separate run, restoring just site 20 at the first missing
high suppresses the stationary alarm through its scheduled tick. -/
namespace Rule30.ForwardLoom.Drum
open HiddenTile
open Ruler (frame)

def flip (x : Row) (j : Int) : Row := fun i => if i=j then !x i else x i

theorem flip_at {x : Row} {j : Int} {n v : Nat} (h : Strip x j n v) (k : Nat) :
    Strip (flip x (j+↑k)) j n (v ^^^ 2^k) := by
  intro i hi
  rw [flip,h i hi,Nat.testBit_xor,Nat.testBit_two_pow]
  split
  · rw [decide_eq_true (by omega),Bool.xor_true]
  rw [decide_eq_false (by omega),Bool.xor_false]

theorem repaired : ∀ i : Fin 33,
    (shift i.val (mark ^^^ 2^63)).testBit (43-i.val)=clock (1268+i.val) 0 := by
  decide +kernel

theorem remedy {x : Row} (h : Strip x (-43) 76 mark) (t : Nat) (u : t≤32) :
    run (flip x 20) t 0=clock (1268+t) 0 := by
  have f : Strip (frame (flip x 20) 0) (-43) 76 (mark ^^^ 2^63) := by
    rw [Ruler.origin];exact flip_at h 63
  have z := (travel f t (43-t) (by omega)).trans (repaired ⟨t,by omega⟩)
  rw [Nat.zero_add,Ruler.frame,show (-43:Int)+↑(43-t)+↑t=0 by omega] at z
  exact z

theorem Mounted.intervene {x : Row} {b : Bool} {w : List Bool} (h : Mounted x (!b) b w) :
    let y := run x (cut b w)
    let z := flip y 20
    y 20=false ∧ clock (cut b w) 20=true ∧ z 20=true ∧
    (∀ i, i≠20 → z i=y i) ∧ run y 32 0=true ∧
    (∀ t, t≤32 → run z t 0=clock (cut b w+t) 0) ∧ run z 32 0=false ∧
    (∀ t, t≤24 → ¬song z t) := by
  have r := (geometry b w).2.2.2.2
  have a := (period (cut b w) 20).trans (by rw [r])
  have b0 : clock (cut b w+32) 0=false :=
    (period _ _).trans (by rw [show (cut b w+32)%1401=1300 by omega]; exact numbers.2.1)
  have z (t : Nat) (u : t≤32) :
      run (flip (run x (cut b w)) 20) t 0=clock (cut b w+t) 0 := by
    rw [remedy h.last t u,period (cut b w+t) 0,
      show (cut b w+t)%1401=1268+t by omega]
  have e := h.last 63 (by decide)
  have e0 : run x (cut b w) 20=false :=
    e.trans (by decide +kernel)
  have d : run x (cut b w+32) 0≠clock (cut b w+32) 0 := h.loss probe0 (by omega)
  rw [b0,run_add] at d
  have q : run (run x (cut b w)) 32 0=true := by
    cases e : run (run x (cut b w)) 32 0 with
    | true => rfl
    | false => exact False.elim (d e)
  refine ⟨e0,a,by simp [flip,e0],fun i hi => by simp [flip,hi],q,z,
    (z 32 (by decide)).trans b0,?_⟩
  intro t ht g
  apply noSong ⟨1268+t,by omega⟩
  intro i
  have v := remedy h.last (t+i.val) (by omega)
  rw [←Nat.add_assoc] at v
  exact v.symm.trans (g i)

end Rule30.ForwardLoom.Drum
