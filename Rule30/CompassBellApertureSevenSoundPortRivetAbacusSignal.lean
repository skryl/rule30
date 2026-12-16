import Rule30.CompassBellApertureSevenSoundPortRivetAbacusMatch

/-! Unbounded input lengths and command counts with fixed
phase-13 local detection. The seven-letter blocks conserve
the number of writes. The initial XOR fixes the ordinary
decision before the long sequence of generated zeros. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Abacus
open Tally (Data unequal)
open Compass.Pulse (Word)

variable {x : Row} {p : Data} {w : Word} {m k i j : Nat}

theorem Install.write (h : Install x p w) (v : Good w.length)
    (l : i<w.length) (r : Nat) (a : r=5 ∨ r=6) :
    let t:=time w.length (start i+r)
    mark (run x (t-1)) w.length (t-1) i 0=false ∧
    mark (run x (t-1)) w.length (t-1) i 2=false ∧
    mark (run x t) w.length t i 0=(!w[i]) ∧ mark (run x t) w.length t i 2=w[i] ∧
    output (run x t) w.length t i r=issued w[i] r := by
  have d := atRead (m:=w.length) (k:=start i+r) (by unfold start;omega) (by unfold start;omega)
  have u := through v (k:=start i+r) (by unfold finish release start;omega)
  have c := d.2
  rw [←d.1] at c
  obtain ⟨q,e,f,g⟩ := h.fresh u c l
  exact ⟨q,e,f,g,(h.flags u c i l).output r⟩

theorem Install.result (h : Install x p w) (v : Good w.length) :
    Aligned x p w ∧
    (Sound.alarmBit.eventually x ↔ halt p w) ∧
    ((∃t,Meter.Thirteen.alarm (run x) t) ↔ halt p w) ∧
    (halt p w ↔ p.1≠p.2) := by
  have e := h.actual v
  have a := (outcome p w v).symm
  refine ⟨h.aligned v,e.exact.1.trans a,e.exact.2.trans a,?_⟩
  rw [outcome p w v]
  rcases p with ⟨u,r⟩
  cases u <;> cases r <;> decide

theorem Install.controls (h : Install x p w) (v : Good w.length) (f : Flips) :
    let y:=movie x w.length f
    let q:=finalData p w.length f
    (∀k,Covers w.length k q →
      view y w.length k=(current (branch p w.length f k) w k).tape) ∧
    ((∃t,Sound.alarmBit.fires (y t)) ↔ halt q w) ∧
    ((∃t,Meter.Thirteen.alarm y t) ↔ halt q w) ∧
    (halt q w ↔ parity (unequal p) f (w.length+1)=true) := by
  have a := (h.verdict v f).exact
  have q := outcome (finalData p w.length f) w v
  rw [count] at q
  exact ⟨h.edited v f,a.1.trans q.symm,a.2.trans q.symm,q⟩

theorem solve (p : Data) (w : Word) (v : Good w.length) :
    let x:=board p w
    Aligned x p w ∧
    (Sound.alarmBit.eventually x ↔ halt p w) ∧
    ((∃t,Meter.Thirteen.alarm (run x) t) ↔ halt p w) ∧
    (halt p w ↔ p.1≠p.2) := (mounted p w).result v

theorem unbounded (n : Nat) :
    ∃w : Word,n<w.length ∧ Good w.length ∧ n<finish w.length ∧
      n<time w.length (finish w.length) ∧
      Meter.Thirteen.FirstAt (fun t=>Sound.alarmBit.fires (run (board (false,true) w) t))
        (time w.length (finish w.length)) ∧
      ¬Sound.alarmBit.eventually (board (false,false) w) := by
  let w : Word := List.replicate (7*(n+1)) false
  have l : w.length=7*(n+1) := by simp [w]
  have v : Good w.length := by unfold Good;omega
  have a := spanBounds v
  have e := (mounted (false,true) w).first v ((outcome _ _ v).mpr rfl)
  refine ⟨w,by omega,v,by unfold finish;omega,?_,e.2.2.2.1,?_⟩
  · rw [coincides];unfold first reach;omega
  intro h
  have p := ((solve (false,false) w v).2.1.mp h)
  exact Bool.false_ne_true ((outcome _ _ v).mp p)

end Abacus

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
