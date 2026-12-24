import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankShieldSchedule

/-! The gate schedule depends only on the meeting time, rank and
lower word. It is the same for every source, every incoming value
and every later eastern continuation. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Shield
open Carrier (Agree ray)

-- Auxiliary witnesses establish that both reference patterns exist.
-- Neither reference preimage is needed to compile an actual source.
private theorem preimage (t : Nat) (j : Int) (y : Row) :
    ∃x : Row,Agree j (ray x t) y := by
  induction t generalizing y with
  | zero =>
    exact ⟨y,fun i _ => by simp [ray,Rule30.run]⟩
  | succ t ih =>
    obtain ⟨x,h⟩ := ih (shift (Commands.undo (false,false) (shift y j)) (-j))
    refine ⟨x,?_⟩
    intro i l
    rw [Carrier.add,h.after 1 i l,translate,shift,Commands.advance_undo _ _ _ (by omega),
      shift,show j+(-j+i)=i by omega]

theorem possible (t n : Nat) (w : Nat → Bool) : both t n w := by
  intro b
  let z : Row := fun i =>
    if i≤↑(tap n)-1 then ray seed (phase t n w) i else if i=tap n then b else true
  obtain ⟨x,h⟩ := preimage t (↑(tap n)+1) z
  refine ⟨x,?_,?_,?_⟩
  · intro i l
    rw [h _ (by omega)]
    exact if_pos l
  · rw [h _ (by omega)]
    unfold z
    rw [if_neg (by omega),if_pos rfl]
  rw [h _ (by omega)]
  unfold z
  rw [if_neg (by omega),if_neg (by omega)]

def effect (x : Row) (t n : Nat) (w : Nat → Bool) (q : Bool) :=
  ∀k : Nat,
    let u := visit t n w k
    let j := gate n
    ray x u (↑j-1)=false ∧ source x u j=(q ^^ decision t n w) ∧
      ray x (u+1) j=(ray x u j ^^ (q ^^ decision t n w))

theorem uniform {x : Row} {t n : Nat} {w : Nat → Bool} {q : Bool}
    (h : installed x t n w q) : effect x t n w q :=
  write (possible t n w) h

theorem compare (a b d n : Nat) (w : Nat → Bool) :
    let t := (route (clockPort a b) d).time
    effect (Bank.compare a b d n w) t n w (decide (a≤b)) :=
  uniform (compared a b d n w)

theorem swapped (a b : Nat) (l : a<b) (d n : Nat) (w : Nat → Bool) :
    let t := (route (clockPort a b) d).time
    effect (Bank.compare a b d n w) t n w true ∧
    effect (Bank.compare b a d n w) t n w false ∧
    ∀k : Nat,
      let u := visit t n w k
      source (Bank.compare a b d n w) u (gate n)≠source (Bank.compare b a d n w) u (gate n) := by
  have a1 := uniform (compared a b d n w)
  have a2 := uniform (compared b a d n w)
  rw [decide_eq_true (by omega)] at a1
  rw [show clockPort b a=clockPort a b from samePort b a,decide_eq_false (by omega)] at a2
  refine ⟨a1,a2,?_⟩
  intro k
  dsimp only
  rw [(a1 k).2.1,(a2 k).2.1]
  exact (show ∀b : Bool,(true ^^ b)≠(false ^^ b) by decide) _

theorem single (d n : Nat) (w : Nat → Bool) :
    let c := Deep.path Deep.origin d
    let i := c.distance+113-displacement c.time n
    (∀e : Bool,deepRow d n w e i=e ∧ effect (deepRow d n w e) c.time n w e) ∧
    (∀j : Int,j≠i → deepRow d n w false j=deepRow d n w true j) := by
  obtain ⟨a,b⟩ := onePin d n w
  exact ⟨fun e => ⟨a e,uniform (recovered d n w e)⟩,b⟩

theorem arbitrarilyFar (d : Nat) : ∃n : Nat,d<gate n := by
  have f (k : Nat) : k≤tap k := by
    induction k with
    | zero => omega
    | succ k ih => exact Nat.le_trans (Nat.succ_le_succ ih) (taller defect (Nat.lt_succ_self _))
  exact ⟨d,by have a := f d;have b := later d;unfold gate;omega⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Shield
