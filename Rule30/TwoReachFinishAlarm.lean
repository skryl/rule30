import Rule30.TwoReachFinishPort

/-!
A stationary pulse at a time fixed by arity, entry, threshold
and horizon. At the final decision block an intervention on one
counter flag can change that pulse. The guard for earlier times
and the guard for the suffix use the same physical strip.
-/
namespace Rule30.Two.Reach.High.Finish
open Rule30.Two.Feedback.Five (State Device detector)
open Rule30.Two.Feedback.Five
open Rule30.Two.Feedback.Wall (place)
open Ray (Label Table)
open Register (Reg encode)
open Recurrent (frame toggle)

variable {m : Nat}

def install (t : Nat) (p : Table m) (s : Ray.State m) (n : Nat) (g : Label m → Bool) :=
  Race.Station.encode (device t p s n g) (encode (code t s))

def span (t : Nat) (q : Label m) (n : Nat) :=
  2049*(price t q (earlier n+1)+116)

def deadline (t : Nat) (q : Label m) (n : Nat) := 13*span t q n+4
def onset (t : Nat) (q : Label m) (n : Nat) := 13*price t q (earlier n)
def site (t : Nat) (q : Label m) (n : Nat) : Int :=
  6*((span t q n:Int)-price t q (earlier n))+7

theorem size (t : Nat) (p : Table m) (s : Ray.State m) (n : Nat) (g : Label m → Bool) :
    let d := device t p s n g
    d.turns+d.delay=span t s.pc n := by
  dsimp only
  unfold Device.delay Device.turns span
  rw [length]
  omega

theorem geometry (t : Nat) (p : Table m) (s : Ray.State m) (n : Nat) (g : Label m → Bool) :
    let v := install t p s n g
    v.start []= -66*(span t s.pc n:Int) ∧ (v.data []).length=72*span t s.pc n+8 := by
  have h := size t p s n g
  dsimp only at h
  simp only [install,Race.Station.encode,Rule30.Two.Feedback.patch,List.length_ofFn,
    Race.Station.size,h]
  simp

private theorem active (b : Bool) : OutPort.encode b=0 ↔ b=true := by cases b <;> decide

theorem pulse (t : Nat) (p : Table m) (s : Ray.State m) (n : Nat) (g : Label m → Bool) (u : Nat) :
    detector.fires (run ((install t p s n g).row []) u) ↔
    u=deadline t s.pc n ∧ yes p s n g=true := by
  have h := size t p s n g
  dsimp only at h
  rw [install,Race.Station.built,Device.pulse,Device.date,h,action,active,deadline]

theorem bounded (t : Nat) (p : Table m) (s : Ray.State m) (n u : Nat) :
    detector.fires (run ((install t p s n (halt p)).row []) u) ↔
    u=deadline t s.pc n ∧ ∃ i, i≤n ∧ stopped p (Pair.source p s i) := by
  rw [pulse,halts]

theorem before (t : Nat) (q : Label m) (n : Nat) : onset t q n<deadline t q n := by
  rw [onset,deadline,span,price]
  omega

def intervene (t : Nat) (p : Table m) (s : Ray.State m) (n : Nat) (g : Label m → Bool) :=
  toggle (run ((install t p s n g).row []) (onset t s.pc n)) (site t s.pc n)

theorem single (t : Nat) (p : Table m) (s : Ray.State m) (n : Nat)
    (g : Label m → Bool) (j : Int) :
    intervene t p s n g j≠run ((install t p s n g).row []) (onset t s.pc n) j ↔
    j=site t s.pc n :=
  Recurrent.toggle_one _ _ _

private theorem locate (a b : Device) (s : State) :
    run ((a.seq b).board s) (13*a.cost)=
    place (frame ((a.seq b).seed (a.seq b).delay s) a.cost) (b.turns+(a.seq b).delay) := by
  funext j
  unfold Device.board Device.placed place frame
  rw [Recurrent.translate]
  congr 1
  unfold Device.turns
  rw [Device.cost_seq]
  omega

private theorem flip (x : Row) (k : Nat) :
    toggle (place x k) (6*(k:Int)+7)=place (toggle x 7) k := by
  funext i
  simp only [toggle,place]
  by_cases e : i=6*(k:Int)+7
  · rw [if_pos e,if_pos (by omega)]
  rw [if_neg e,if_neg (by omega)]

theorem changed (t : Nat) (p : Table m) (s : Ray.State m) (n : Nat)
    (g : Label m → Bool) (h : (origin t p s n).val.testBit 1=true) (u : Nat) :
    detector.fires (run (intervene t p s n g) u) ↔
    onset t s.pc n+u=deadline t s.pc n ∧
      output t p s n g (Register.swap (origin t p s n))=true := by
  let a := front t p s n
  let b := terminal t p s n g
  have f : a.cost=price t s.pc (earlier n) := lead_cost _ _ _ _
  have z : (a.seq b).turns+(a.seq b).delay=span t s.pc n := size _ _ _ _ _
  have eq : (a.seq b).turns=a.cost+b.turns := by
    rw [Device.turns,Device.turns,Device.cost_seq,Nat.add_assoc]
  rw [eq] at z
  have r : site t s.pc n=6*↑(b.turns+(a.seq b).delay:Nat)+7 := by unfold site;omega
  have o : onset t s.pc n=13*a.cost := by rw [onset,f]
  have v := edited (arrive ((device t p s n g).start (device t p s n g).delay
    (encode (code t s)))) h
  have c : b.Clear (a.seq b).delay := Device.generous (by rw [Device.cost_seq];omega)
  have w := v.pulse c u
  rw [finish,active] at w
  rw [intervene,install,Race.Station.built,o,r]
  change detector.fires (run (toggle (run ((a.seq b).board _) _) _) _) ↔ _
  rw [locate,flip,deadline]
  have j : (terminal t p s n g).turns+(device t p s n g).delay=b.turns+(a.seq b).delay := rfl
  refine w.trans (and_congr ?_ Iff.rfl)
  rw [j]
  omega

end Rule30.Two.Reach.High.Finish
