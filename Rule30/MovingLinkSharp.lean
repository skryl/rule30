import Rule30.MovingLinkWord

/-! A contiguous test covering the old station must inspect at least
13 cells to exclude every offset of the medium, without phase input. -/
namespace Rule30.MovingLink
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Frontier.Diagonal (bit)

private def exampleFor : Nat → Nat × Nat × Nat
  | 0 => (0,36,266)
  | 1 => (0,220,100)
  | 2 => (5,296,279)
  | 3 => (4,795,319)
  | 4 => (4,795,159)
  | 5 => (0,92,528)
  | 6 => (0,60,527)
  | 7 => (0,60,526)
  | 8 => (0,36,525)
  | 9 => (0,36,524)
  | 10 => (0,36,523)
  | _ => (0,36,314)

set_option maxHeartbeats 4000000 in
private theorem table : ∀ j : Fin 12,
    let u := exampleFor j.val
    u.2.1 ∈ safe (u.1%13) ∧
    ∀ i : Fin 12, lay 0 u.1 u.2.1 (↑i.val-↑j.val)=bit (↑u.2.2+↑i.val) := by
  decide +kernel

theorem twelve (d : Int) (j : Fin 12) :
    ∃ x t, Locked x d t ∧ Match x (d-↑j.val) 12 := by
  let u := exampleFor j.val
  refine ⟨lay d u.1 u.2.1,u.1,⟨lower _ _ _,u.2.1,(table j).1,
    fun _ _ => (upper _ _ _ _).symm⟩,↑u.2.2,?_⟩
  intro i k
  refine Eq.trans ?_ ((table j).2 ⟨i,k⟩)
  simp only [lay]
  split <;> split <;> first | omega | congr 1 <;> omega

end Rule30.MovingLink
