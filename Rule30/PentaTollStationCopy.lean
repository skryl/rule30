import Rule30.PentaTollStationRead

/-! At every delivery time, the ordinary update would have
written a low. The actual cell is therefore exactly the copied
bit. Every changed cell, and only a changed cell, indicates an
earlier raw high on the very same column. -/
namespace Rule30.Penta.Toll.Station.Driver
open Rule30.HiddenTile.Holly.Home (period)
set_option Elab.async false
variable {Q : Type} (u : Driver Q)

theorem unraised (k : Nat) : u.line.base u.install (u.D*(k+u.N)) (-1)=false := by
  have g := (u.valid.visits u.ready (u.D*(k+u.N))).base
  have e := u.cardsAt (k+u.N) 0 u.pos
  rw [Nat.add_zero] at e
  rw [g,e]
  simp [card,u.blank (k+u.N) (by omega)]

theorem ordinaryLow (t k : Nat) (e : t+1=period*(u.D*(k+u.N))) :
    step (u.film t) (-1)=false := by
  have q := u.unraised k
  cases w : u.D*(k+u.N) with
  | zero => rw [w,Nat.mul_zero] at e;omega
  | succ i =>
    rw [w,u.line.next] at q
    rw [w,Nat.mul_succ] at e
    have a : t=period*i+69536 := by unfold period at *;omega
    rw [a,film,u.line.within _ _ _ (by unfold period;decide)]
    exact q

theorem copy (k : Nat) :
    u.film (period*(u.D*(k+u.N))) (-1)=u.film (period*k+8) (-1) := by
  rw [film,u.line.within _ _ _ (by unfold period;decide)]
  change u.line.movie u.install (period*(u.line.arrives k)+0) (-1)=_
  rw [u.line.within _ _ _ (by unfold period;decide),run,u.line.atTurn,u.line.copied,raise,
    if_pos rfl,show u.line.base u.install (u.line.arrives k) (-1)=false from u.unraised k,
    Bool.false_or]

theorem changed (t : Nat) (j : Int) :
    u.film (t+1) j≠step (u.film t) j ↔
    j= -1 ∧ ∃k,t+1=period*(u.D*(k+u.N)) ∧ u.film (period*k+8) (-1)=true := by
  constructor
  · rw [u.rule,←u.arrives]
    by_cases e : j= -1
    · cases a : u.line.voltage u.film (t+1) <;> simp [e]
    simp [e]
  rintro ⟨rfl,k,e,a⟩
  rw [u.ordinaryLow t k e,e,u.copy,a]
  decide

theorem entryBit (j : Nat) : u.film (period*(u.D*j)) (-1)=u.physical j := by
  have a := u.cardsAt j 0 u.pos
  have b := u.valsAt u.physical j 0 u.pos
  rw [Nat.add_zero] at a b
  have q := (u.valid.visits u.ready (u.D*j)).command
  rw [a,b] at q
  exact (congrArg (fun z => z (-1)) (u.line.within u.install (u.D*j) 0 (by
    unfold period;decide))).trans q

theorem exactTap (k : Nat) : u.film (period*k+8) (-1)=u.physical (k+u.N) := by
  rw [←u.copy,u.entryBit]

end Rule30.Penta.Toll.Station.Driver
