import Rule30.CompassBellApertureSevenFuseTail

namespace Rule30.Watched.Control.Seven.Edge.Fuse
open Harbor (detector)

def east : Nat := 0xd6a552901152225a34d95d5470377f0e3d18520

theorem initial : base=Spark.wall 7 6868 := by
  have h := Harbor.walk (n:=7) (x:=42) (t:=0) (by decide +kernel)
  rw [base,Spark.quietRow,FeedRail.moved,←run_add,Harbor.seed,if_pos rfl,h.1]
  rfl

def sample : Nat := 0x552901152225a34d95d5470377f0e3d18520

theorem layout : Harbor.rail 7=FeedRail.insert 143 sample (fun i => Harbor.rail 7 (143+i)) := by
  have u : ∀ j : Fin 143,Harbor.rail 7 j.val=sample.testBit (143-1-j.val) := by
    decide +kernel
  funext i
  rw [FeedRail.insert]
  split
  · exact u ⟨_,by assumption⟩
  rw [show 143+(i-143)=i by omega]

theorem baseWhole : Spark.wall 7 6868=build (fun i => Harbor.rail 7 (143+i)) east := by
  rw [Spark.wall]
  conv => lhs;rw [layout]
  have l : east=Motion.prepend 143 sample 6868 := by decide +kernel
  rw [l]
  exact FeedRail.place _ (Motion.bottom 143 sample 6868) (Motion.trim 143 sample 6868)

def extent (n : Nat) := 286*due n+4

def code : Encoding where
  left := Spark.west
  right := ⟨[false],by decide⟩
  start w := -↑(extent w.tail.length)
  data w := (List.range (extent w.tail.length+157)).map
    (fun i => preload w.tail.length (w.head?.getD false) (↑i-↑(extent w.tail.length)))

theorem encoded (w : List Bool) :
    code.row w=preload w.tail.length (w.head?.getD false) := by
  let n := w.tail.length
  let b := w.head?.getD false
  let d := extent n
  funext i
  rw [Encoding.row]
  by_cases l : i< -↑d
  · rw [if_pos (show i<code.start w from l)]
    change Spark.west.read (-↑d-i-1).toNat=preload n b i
    rw [Spark.western]
    have e := start n b (5+(-↑d-i-1).toNat) (by omega)
    rw [show -(↑(286*due n+(5+(-↑d-i-1).toNat):Nat):Int)=i by unfold d extent at *;omega] at e
    exact e.symm
  rw [if_neg (show ¬i<code.start w from l)]
  have m : (code.data w).length=d+157 := by simp [code,d,n]
  by_cases r : i≤156
  · rw [dif_pos (by rw [m];change (i- -↑d).toNat<_ ;omega),List.get_eq_getElem]
    simp only [code,List.getElem_map,List.getElem_range]
    rw [show (↑((i- -↑(extent w.tail.length)).toNat):Int)-↑(extent w.tail.length)=i by
      change (↑((i- -↑d).toNat):Int)-↑d=i;omega]
  rw [dif_neg (by rw [m];change ¬(i- -↑d).toNat<_ ;omega)]
  have z (k : Nat) : code.right.read k=false := by
    change (⟨[false],by decide⟩ : Period).read k=false
    simp [Period.read]
  change _=preload n b i
  have a : preload n b i=base i := (fit n b).2 0 (by omega) i (by omega)
  rw [z,a,initial,baseWhole,build,if_neg (by omega)]
  exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show east<2^156 by decide +kernel)
    (Nat.pow_le_pow_right (by decide) (by omega)))).symm

theorem exactTimes (n : Nat) (b : Bool) (j : Nat) :
    detector.fires (run (code.row (b::List.replicate n false)) j) ↔
      b=true ∧ ∃ k,j=15*n+28+30*k := by
  rw [encoded,List.tail_cons,List.length_replicate]
  rw [show 15*n+28=due n+17 by unfold due;omega]
  exact fires n b j

end Rule30.Watched.Control.Seven.Edge.Fuse
