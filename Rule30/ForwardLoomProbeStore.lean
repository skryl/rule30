import Rule30.ForwardLoomProbeBit
import Rule30.WatchRayCompare

/-! There is no finite limit on the common prefix of generated
Vault words which the stationary discriminator can separate.
The western setup is shared by each pair. -/
namespace Rule30.ForwardLoom.Probe
open Watched.Control Motion Motion.Vault
open Seam (doubleLow firstGap)

theorem saved {s : Slot} {x : Nat} (h : s.pattern.has x) (d start k : Nat) :
    ∃ i j,i<j ∧ j≤2^k ∧
    let u := data [invert d] x (start+i)
    let v := data [invert d] x (start+j)
    u%2^k=v%2^k ∧ ∃ r<Ray.bound d (2^k),
      Split u v r ∧ k≤stop r (extra u v r) ∧
      ¬doubleLow (source u v r) ∧ firstGap (second u v r) (stop r (extra u v r)) := by
  obtain ⟨i,j,a,b,z,n,t,g,e⟩ := Ray.deep h d start k
  let u := data [invert d] x (start+i)
  let v := data [invert d] x (start+j)
  have f : Split u v n := by
    refine ⟨e.1,?_⟩
    intro m
    exact e.2 (congrArg (fun l => Ray.position (Ray.extra n g ^^ Ray.extract g l)) m)
  have l : k≤stop n (extra u v n) := by
    by_cases p : k≤stop n (extra u v n)
    · exact p
    have w : Seam.LeftOf (source u v n) (second u v n) k := by
      intro i y
      by_cases q : i≤0
      · rw [source,second,build,build,if_pos q,if_pos q]
      obtain ⟨j,rfl⟩ : ∃j : Nat,i=1+↑j := ⟨(i-1).toNat,by omega⟩
      rw [source,second,Watched.Control.right,Watched.Control.right]
      exact ((Watched.Match.same z) j (by omega)).trans
        (Watched.initial _ _ j (by omega)).symm
    have j := optimal f
    exact False.elim (Bool.false_ne_true (j.2.2.symm.trans
      ((w.propagate (stop n (extra u v n)+1) 0 (by omega)).symm.trans j.2.1)))
  exact ⟨i,j,a,b,z,n,t,f,l,f.signal.1,f.signal.2.1⟩

end Rule30.ForwardLoom.Probe
