import Rule30.BobbinLogicReturnTransferExit

/-! Every round boundary has a live smaller timer, an increased
accumulator and a uniquely decodable full controller. The decoder
does not use the number of elapsed rounds. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Transfer
open Action (act below)
open Drift (Sends)
set_option Elab.async false
set_option maxRecDepth 6000

theorem unique {m n : Nat} {s t : State}
    (h : pad m (store s)=pad n (store t)) : s=t := by
  have a := run m s
  have b := run n t
  rw [h] at a
  have q := List.append_cancel_left (a.1.symm.trans b.1)
  have r := (List.cons.inj q).1
  have v := a.2.symm.trans b.2
  cases s
  cases t
  cases r
  cases v
  rfl

theorem retained {u : Tape} {y : Nat} (g : ready u y)
    (x m j : Nat) (s : State) (h : j≤y) :
    ∃v,ready v (y-j) ∧
      turns (state u x m s) (15*j)=state v (x+j) (m+j) s := by
  induction j with
  | zero => exact ⟨u,g,rfl⟩
  | succ j ih =>
    obtain ⟨v,a,e⟩ := ih (by omega)
    rw [show y-j=(y-(j+1))+1 by omega] at a
    obtain ⟨b,p,r⟩ := step a (x+j) (m+j) s
    exact ⟨b,p,by rw [Nat.mul_succ,turns.add,e,r];rfl⟩

theorem stage (s : State) (x y j : Nat) (h : j≤y) :
    let w := literal s x y
    ∃v,ready v (y-j) ∧
      Fifo.read w (stamp w (15*j))=state v (x+j) j s := by
  dsimp only
  rw [Fifo.exact,installed]
  simpa only [Nat.zero_add] using retained (armed y) x 0 j s h

theorem present (v : Tape) (x j : Nat) (s : State) :
    (state v x j s).ones≠[] := by
  simp [state,block]

theorem distinct {d : Tape} {y z : Nat}
    (g : ready d y) (h : ready d z) (e : y<z) : False := by
  obtain ⟨r,b⟩ := Nat.exists_eq_add_of_le (show 15*y+1≤15*z by omega)
  have k : act d (Drift.flat (15*y)++[4])=Drift.flat (15*y)++[4] := by
    have v := h.1
    rw [b,Drift.flat.add,Drift.flat.add,Action.extend] at v
    exact (List.append_inj v (Action.length _ _)).1
  rw [Action.extend,g.1,g.2] at k
  exact absurd (List.append_cancel_left k) (by decide +kernel)

theorem unambiguous {d : Tape} {y z : Nat} (g : ready d y) (h : ready d z) : y=z :=
  Nat.le_antisymm (Nat.le_of_not_gt (distinct h g)) (Nat.le_of_not_gt (distinct g h))

theorem timer_injective {y z : Nat} (h : timer y=timer z) : y=z :=
  unambiguous (armed y) (h.symm ▸ armed z)

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Transfer
