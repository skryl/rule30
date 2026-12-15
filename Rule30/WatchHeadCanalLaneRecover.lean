import Rule30.WatchHeadCanalLaneBounds

/-! Recover the actual common preimage on the two diagnostic
cones. An alleged competing preimage has a rightmost difference
which would survive to the prescribed terminal strip. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Lane.Slice
open Packet

theorem recover {x : Row} {a : Int} {z t w y : Nat} (p : Across z t w y)
    (known : ∀ i : Nat, i<2*t → z.testBit (w+i)=x (a+↑w+↑i))
    (e : Has (run x t) (a+↑t) w y) : Has x a (w+2*t) z := by
  let v : Row := fun j => if a≤j ∧ j<a+↑w then z.testBit (j-a).toNat else x j
  have k : Has v a (w+2*t) z := by
    intro i l
    by_cases h : i<w
    · rw [show v (a+↑i)=z.testBit i by
        simp only [v,if_pos (by omega : a≤a+↑i ∧ a+↑i<a+↑w),show (a+↑i-a).toNat=i by omega]]
    have f := known (i-w) (by omega)
    rw [show w+(i-w)=i by omega,show a+↑w+↑(i-w:Nat)=a+↑i by omega] at f
    simp only [v,if_neg (by omega : ¬(a≤a+↑i ∧ a+↑i<a+↑w)),f]
  have r : v=x := by
    apply Classical.byContradiction; intro d
    have same (j : Int) (l : j≥a+↑w) : v j=x j := by
      simp only [v,if_neg (by omega : ¬(a≤j ∧ j<a+↑w))]
    obtain ⟨j,g⟩ := exists_rightmost (r:=a+↑w-1) d (fun i h => same i (by omega))
    have lo : a≤j := by
      apply Classical.byContradiction; intro u
      exact g.1 (by simp only [v,if_neg (by omega : ¬(a≤j ∧ j<a+↑w))])
    have hi : j<a+↑w := by
      apply Classical.byContradiction; intro u
      exact g.1 (same j (by omega))
    have h := (p k (j-a).toNat (by omega)).symm.trans (e _ (by omega))
    rw [show a+↑t+↑(j-a).toNat=j+↑t by omega] at h
    exact (g.after t).1 h
  rw [←r];exact k

theorem switched {x : Row} {a : Int} {w z : Nat} (h : Has x a w z) (k : Nat) :
    Has (flip x (a+↑k)) a w (z ^^^ 2^k) := by
  intro i e
  rw [Nat.testBit_xor,Nat.testBit_two_pow,h i e,flip,trial]
  by_cases p : i=k
  · simp [p]
  rw [if_neg (by omega),decide_eq_false (by omega),Bool.xor_false]

variable (n : Nat)

theorem common : Has (board 0 n true) (floorAt n) 255240 initial := by
  apply recover full
  · intro i h
    rw [inputAt _ h,show floorAt n+↑(127620:Nat)+↑i=root 0 n+↑i by unfold floorAt;omega]
    rw [board,if_pos rfl]
    exact (surface 0 n i).symm
  rw [endAt]
  exact aligns n

theorem parentCone :
    Has (run (edit 0 n 7 7362) 56448) (topAt n) 59518 outputParent := by
  have h := switched (through (common n)) 127627
  rw [←changeParent,show floorAt n+↑(7362:Nat)+↑(127627:Nat)=(live 0 n).tap 7+↑(7362:Nat)
    by rw [(pins 0 n).2.2.1,floorAt];omega] at h
  have p : Has (edit 0 n 7 7362) (floorAt n+↑(7362:Nat)) 240516 parentTrial := h
  have q := outputParent_certified (fun i l => p i (by omega))
  rw [show floorAt n+↑(7362:Nat)+↑(56448:Nat)=floorAt n+↑(63810:Nat) by omega,endAt] at q
  exact q

theorem birthCone :
    Has (run (edit 0 n 7 6930) 56880) (topAt n) 59067 outputBirth := by
  have h := switched (receipt_certified (common n)) 127627
  rw [←changeBirth,show floorAt n+↑(6930:Nat)+↑(127627:Nat)=(live 0 n).tap 7+↑(6930:Nat)
    by rw [(pins 0 n).2.2.1,floorAt];omega] at h
  have p : Has (edit 0 n 7 6930) (floorAt n+↑(6930:Nat)) 241380 birthTrial := h
  have q := outputBirth_certified (fun i l => p i (by omega))
  rw [show floorAt n+↑(6930:Nat)+↑(56880:Nat)=floorAt n+↑(63810:Nat) by omega,endAt] at q
  exact q

theorem headCone :
    Has (run (edit 0 n 1 0) 63810) (topAt n) 50580 outputHead := by
  have h := switched (common n) 127637
  rw [←changeHead,show floorAt n+↑(127637:Nat)=(live 0 n).tap 1+↑(0:Nat)
    by rw [(pins 0 n).1,floorAt];omega] at h
  have p : Has (edit 0 n 1 0) (floorAt n) 255240 headTrial := h
  have q := outputHead_certified (fun i l => p i (by omega))
  rw [endAt] at q
  exact q

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Lane.Slice
