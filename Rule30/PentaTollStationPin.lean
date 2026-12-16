import Rule30.PentaTollStationCard

/-! Selecting the entry command by OR at site −1 preserves
all remaining program bits. The outgoing signal at tick eight
is read at that same site. -/
namespace Rule30.Penta.Toll.Station
open Rule30.Two.Feedback hiding period
open Rule30.Two.Feedback.Control
open Rule30.HiddenTile.Holly.Home (period)
open Five (Device Held)
open Chart (Pair Label)
set_option Elab.async false

structure Card.Admit (c : Card) (u : Bool) (p : Pair) : Prop where
  pin : c.mode.pin p=(c.bit || u)
  fresh : u=true → c.mode=Mode.entry ∧ c.bit=false

namespace Card
variable {x y : Row} {c : Card} {p : Pair} {u : Bool}

theorem ordinary (e : c.mode.pin p=c.bit) :
    Carries c.slot (c.mode.addr p) (c.dest p) := by
  have q := @carries c p
  rw [e] at q
  intro x y h;exact q h

theorem admit (g : c.Admit u p) (h : Held x (c.load c.bit y) (c.mode.addr p)) :
    x (-1)=c.bit ∧ Held (raise x u) (c.load (c.mode.pin p) y) (c.mode.addr p) := by
  cases u with
  | false =>
    have a : c.mode.pin p=c.bit := (g.pin.trans (by simp))
    have m := Mode.header (m:=c.mode) (p:=p) (y:=c.endTape y)
      (by rw [a];exact h : Held x (Dense.load (c.mode.list (c.mode.pin p)) (c.endTape y)) _)
    rw [off,a]
    exact ⟨m.1.trans a,h⟩
  | true =>
    obtain ⟨r,b⟩ := g.fresh rfl
    rw [g.pin,load,Mode.list,r,if_neg (by decide),Device.tape_append,b]
    rw [load,Mode.list,r,if_neg (by decide),Device.tape_append,b] at h
    have v : Five.Live x [false] (Dense.load Mode.right.tape (c.endTape y)) (Mode.entry.addr p) := h
    have e : raise x true=Recurrent.toggle x (-1) := by
      funext j
      by_cases q : j= -1
      · rw [q,raise,Recurrent.toggle,if_pos rfl,if_pos rfl,v.command];rfl
      rw [raise,Recurrent.toggle,if_neg q,if_neg q]
    rw [e]
    exact ⟨v.command,v.reverse⟩

theorem pass (g : c.Admit u p) (h : Held x (circuit c.slot y) (c.mode.addr p)) :
    x (-1)=c.bit ∧ raise x u (-1)=c.mode.pin p ∧
    run (raise x u) 8 (-1)=c.mode.echo p ∧
    Boarding (drift (raise x u) 10270 (-4740)) y (c.dest p) ∧
    Held (run (raise x u) period) y (c.dest p) := by
  obtain ⟨l,v⟩ := admit (y:=gate (flight y)) g h
  have q := Mode.header (m:=c.mode) (p:=p) (y:=c.endTape (gate (flight y))) v
  exact ⟨l,q.1,q.2.1,Carries.launch (carries c p) v,Carries.round (carries c p) v⟩

end Card
end Rule30.Penta.Toll.Station
