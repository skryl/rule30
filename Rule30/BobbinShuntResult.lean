import Rule30.BobbinShuntSplit
import Rule30.BobbinShuntBlast

/-! A physically installed three-way switch fires every four sweeps in any surviving register. Only the negative branch keeps circulating. The earlier guard controls the stationary alarm. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Gear.Shunt
open HiddenTile.Ivy.Fifo (Word line)
open Ring (Pair Bank stage tally)
open Counter (stock stockStep data inc value)
set_option Elab.async false
set_option maxRecDepth 12000

open Weft (Port)
open Rotor.Front.Pair.Compass

variable (p : Port) (x y : Word) {l r : Bank} {c : Pair}

theorem physicalAlarm :
    let z := Weft.row p.task x y
    let q := CTS.initial source (loaded p x y)
    Weft.simulation.Rel q z ∧
    (Watched.alarm.eventually z ↔ Halts CTS.next CTS.halted q) ∧
    (Watched.alarm.eventually z ↔ p.accept x=true) ∧
    (p.accept x=true → Weft.seen p.task x y (Weft.launch p.task x y+Weft.size p.task) X ∧
      Weft.seen p.task x y (Weft.limit p.task x y) [] ∧
      Weft.time p.task x y (Weft.limit p.task x y)<Weft.due p.task x y ∧
      Watched.Control.First z (Weft.due p.task x y)) ∧
    (p.accept x=false → ∀t,¬Watched.alarm.fires (run z t)) :=
  ⟨Weft.begins p.task x y,Weft.sound p.task x y,Weft.detector p.task x y,
    fun e => ⟨(Weft.echo p.task x y e).2.2.1,(Weft.final p.task x y e).2⟩,Weft.quiet p.task x y⟩

theorem visits (c d : Pair) (n : Nat) : ∃j,n≤j ∧ j<n+4 ∧ value c j=d := by
  have a (e f : Pair) : e=f ∨ inc e=f ∨ inc (inc e)=f ∨ inc (inc (inc e))=f := by
    rcases e with ⟨b,g⟩
    rcases f with ⟨r,s⟩
    cases b <;> cases g <;> cases r <;> cases s <;> decide
  rcases a (value c n) d with h|h|h|h
  · exact ⟨n,by omega,by omega,h⟩
  · exact ⟨n+1,by omega,by omega,h⟩
  · exact ⟨n+2,by omega,by omega,h⟩
  exact ⟨n+3,by omega,by omega,h⟩

theorem allPairs (e : p.accept x=false) (a : p.code x y=seed (l++c::r))
    (n : Nat) (d : Pair) :
    ∃j,n≤j ∧ j<n+4 ∧
      let w := l++c::r
      let t := atSweep p x y w j
      let u := atSweep p x y w (j+1)
      Cycle p x y t u (stage j) l c d ∧
      Broadcast (loaded p x y) t u (stage j) l r c := by
  obtain ⟨j,g,f,h⟩ := visits c d n
  refine ⟨j,g,f,?_,?_⟩
  · rw [←h]
    exact automatic p x y e a j
  have q := (installed p x y e a j).2.2.1
  have b : atSweep p x y (l++c::r) (j+1)=atSweep p x y (l++c::r) j+
      (work (l++c::r)+Ring.cost (stage j)) := by rw [atSweep,time,←Nat.add_assoc];rfl
  rw [b]
  exact broadcast q

theorem beyond (e : p.accept x=false) (a : p.code x y=seed (l++c::r))
    (h : Nat) (d : Pair) :
    let n := h+Weft.Deadline.budget (Weft.encoding p.task x.length) (x++y)
    let w := l++c::r
    ∃j,n<j ∧ j≤n+4 ∧
      let t := atSweep p x y w j
      let u := atSweep p x y w (j+1)
      n<Weft.time p.task x y t ∧ Weft.seen p.task x y t (page (stage j) w) ∧
      Cycle p x y t u (stage j) l c d ∧
      Broadcast (loaded p x y) t u (stage j) l r c ∧
      ∀s,¬Watched.alarm.fires (run (Weft.row p.task x y) s) := by
  let n := h+Weft.Deadline.budget (Weft.encoding p.task x.length) (x++y)
  obtain ⟨j,k,g,f,b⟩ := allPairs p x y e a (n+1) d
  have q := installed p x y e a j
  exact ⟨j,k,by change j≤n+4;omega,Nat.lt_of_lt_of_le k q.2.1,q.2.2.2,f,b,Weft.quiet p.task x y e⟩


end Rule30.ForwardLoom.Bobbin.Fifo.Gear.Shunt
