import Rule30.ForwardScoutSchedule

/-!
Success is the next strictly longer blank interval. The same
clearance that guarantees a hit implies that every earlier
unsuccessful scout has stopped before its launch.
-/
namespace Rule30.ForwardScout
open Rotor.Front.Pair.Compass
open Queue (data budget)
open CTS (Program)
open ForwardTandem (Aligned Film Cursor blank clear)
open ForwardDuet (distance)
open ForwardLocal (lag left)

variable {p : Program} {L : Film} {a b : Cursor} {s i j m k : Nat}

theorem find (f : Aligned p L a s) (k : Nat) :
    ∃ r, Aligned p L ⟨a.time+k,r⟩ (s+k) := by
  have pos := Nat.add_pos_left f.positive k
  obtain ⟨r,h⟩ := ForwardTandem.present p (s+k) pos
  rw [←f.future] at h
  refine ⟨r,pos,?_,h⟩
  intro u
  change L (a.time+k+u)=_
  rw [Nat.add_assoc,f.future,Nat.add_assoc]

theorem early (f : Aligned p L a s) (h : blank (L (a.time+k)) a.ray=true) :
    lag a<budget (data p).length k := by
  by_cases e : budget (data p).length k≤lag a
  · rw [ForwardDuet.soon f e] at h
    contradiction
  omega

theorem launchable (f : Aligned p L a s) (e : s=2^j*(2*m+1)) :
    hit (lag a) (left a) (L (a.time+2^j)) := by
  obtain ⟨r,g⟩ := find f (2^j)
  apply deeper g
  have u : r< -2 := g.high.1
  have z : a.ray< -2 := f.high.1
  have y : r<a.ray := by
    by_cases d : a.ray≤r
    · have v := (clear ..).mp (f.new e) r d u
      have w : L (a.time+2^j) r=true := g.high.2.1
      rw [w] at v
      contradiction
    omega
  simp only [distance]
  omega

theorem free (f : Aligned p L a s) (e : s=2^j*(2*m+1)) (k : Nat)
    (pos : 0<k) (lt : k<2^j) :
    ∃ i, miss (lag a) (left a) (L (a.time+k)) i ∧
      budget (data p).length k+i<budget (data p).length (2^j) := by
  obtain ⟨r,g⟩ := find f k
  have low : a.ray≤r := by
    by_cases d : r<a.ray
    · have w : blank (L (a.time+k)) a.ray=true :=
        (clear ..).mpr (fun i h u => g.high.2.2 i (by change r<i;omega) u)
      rw [f.before e k pos lt] at w
      contradiction
    omega
  refine ⟨_,shallow g ?_,?_⟩
  · simp only [distance]
    omega
  have w : blank (L (a.time+k+(2^j-k))) r=true := by
    rw [Nat.add_assoc,Nat.add_sub_of_le (Nat.le_of_lt lt)]
    exact (clear ..).mpr (fun i h u => (clear ..).mp (f.new e) i (by omega) u)
  have b := early g (k:=2^j-k) w
  have z := ForwardDuet.times (data p).length k (2^j-k)
  rw [Nat.add_sub_of_le (Nat.le_of_lt lt)] at z
  omega

theorem patrol (f : Aligned p L a s) (e : s=2^j*(2*m+1)) :
    Patrol L a.time (data p).length (lag a) (left a) (lag a) (2^j) :=
  schedule (early f (f.new e)) (launchable f e) (free f e)

end Rule30.ForwardScout
