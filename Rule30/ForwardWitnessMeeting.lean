import Rule30.ForwardWitnessWord

/-!
On empty the first short endpoint can already coincide with
the marker pair. In this case the reading signals immediately.
Otherwise the search reaches that pair and ends there.
-/
namespace Rule30.ForwardWitness
open Rotor.Front.Pair.Compass
open Queue (data panel)
open CTS (Program)
open ForwardBounce (level Desk)
open ForwardRhythm (Edge Track End Active Read Hit)
open ForwardBeat (raw clear)

variable {p : Program} {n O : Nat} {e : Hit} {z : Edge} {i : Int} {x : Desk}

theorem atEnd (h : End p O true n x i) (g : Track p O n [] z) :
    raw x 0≠clear ↔ x.lag=z.port.pose.lag := by
  obtain ⟨u,k,f⟩ := h.ready.seek h.date (ForwardRhythm.last_level ..)
  have v : u.pose.lag=z.port.pose.lag := by
    rw [f.delay,g.placed.delay,show level n []=3*n by simp [level,Queue.limit]]
    rfl
  have b := k.2.count
  obtain ⟨_,_,_,a⟩ := h.ready
  rw [←v]
  constructor
  · intro c
    by_cases l : x.lag<u.pose.lag
    · rw [f.delay] at l
      have j := ForwardBeat.openPair p f.level x.lag l
      rw [raw,Ruler.origin,a,ForwardEdge.film,h.date] at c
      exact False.elim (c (Prod.ext j.1 j.2))
    omega
  intro l
  have j := ForwardBeat.struck f
  rw [raw,Ruler.origin,f.scene] at j
  rw [raw,Ruler.origin,a,ForwardEdge.film,h.date,l]
  exact j

theorem tentative (h : Active p O true n [] x i) (g : Track p O n [] z)
    (v : Read (data p).length x i e) :
    0<e.short ∧ (raw (e.out (data p).length) 0≠clear ↔
      (e.out (data p).length).lag=z.port.pose.lag) := by
  obtain ⟨_,m,k,_,_,a⟩ := h.drain
  obtain rfl := v.unique m
  refine ⟨?_,atEnd a g⟩
  rw [h.clock] at v
  have j := (timings v).2.2
  split at j
  · rename_i c
    obtain ⟨_,_,_,u⟩ := v
    rw [if_pos c] at u
    rw [k] at u
    simp at u
  rw [j]
  exact Nat.mul_pos (by decide) (Nat.two_pow_pos _)

theorem together (h : End p O true n x i) (g : Track p O n [] z)
    (v : Read (data p).length x i e) : (e.out (data p).length).lag=z.port.pose.lag := by
  have u := (ForwardBeat.meeting g h v).2.1
  exact u

end Rule30.ForwardWitness
