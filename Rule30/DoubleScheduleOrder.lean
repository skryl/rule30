import Rule30.DoubleScheduleMaskBounds

/-! Which tables can enter both zero intervals on the same command? -/
namespace Rule30.Double

def State.scaled (p : Fin 16) (i j : Int) : State := ⟨State.down p,30*i,16*j⟩

namespace Mask

/-- On a first joint report, the preceding command had B equal to
one. Its phase enabled the B debit and its table bit enabled C. -/
theorem bit_of_entry {m : Table} {s : State} (h : s.tag=3)
    (prior : (prev m s).tag=0) : ∃ p : Fin 16, p≠0 ∧ m p=false := by
  obtain ⟨b,c⟩ := (State.tag_three s).mp h
  obtain ⟨u,v⟩ := (State.tag_eq_zero _).mp prior
  have a : State.up s.a≠0 := by
    intro e
    simp [prev,State.prev,b,e] at u
  refine ⟨State.up s.a,a,?_⟩
  cases e : m (State.up s.a) with
  | false => rfl
  | true => simp [prev,State.prev,State.p,b,c,a,e] at v

theorem scaled_entry (m : Table) (p : Fin 16) (hp : p≠0) (bit : m p=false)
    (i j : Int) :
    firstB m (State.scaled p i j)=32*i ∧ firstC m (State.scaled p i j)=32*j := by
  let s := State.scaled p i j
  have up : State.up (State.down p)=p := (by decide : ∀ a, State.up (State.down a)=a) p
  have b : (atTime m s (32*i-1)).b≠0 ∧ (atTime m s (32*i)).b=0 := by
    rw [atTime_pred,atTime_block]
    simp [s,State.scaled,prev,State.prev,up,hp]
  have c : (atTime m s (32*j-1)).c≠0 ∧ (atTime m s (32*j)).c=0 := by
    rw [atTime_pred,atTime_block]
    simp [s,State.scaled,prev,State.prev,State.p,up,hp,bit,show (30*i-30*j+1)%2=1 by omega]
  simp only [ne_eq,(b_interval m s).2] at b
  simp only [ne_eq,(c_interval m s).2] at c
  change firstB m s=32*i ∧ firstC m s=32*j
  omega

theorem scaled_first (m : Table) (p : Fin 16) (hp : p≠0) (bit : m p=false)
    (i j : Int) :
    let s := State.scaled p i j
    first m s=32*min i j ∧ (atTime m s (32*min i j)).tag =
      (if i<j then 1 else if j<i then 2 else 3) := by
  let s := State.scaled p i j
  obtain ⟨b,c⟩ : firstB m s=32*i ∧ firstC m s=32*j := scaled_entry m p hp bit i j
  obtain ⟨u,v⟩ := b_interval m s
  obtain ⟨x,y⟩ := c_interval m s
  constructor
  · change min (firstB m s) (firstC m s)=_
    omega
  · rw [State.tag]
    have := v (32*min i j)
    have := y (32*min i j)
    unfold s at *
    split <;> split <;> split <;> (first | omega | split <;> omega)

end Mask
end Rule30.Double
