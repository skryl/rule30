import Rule30.CompassGrowthCounterRaceReboundBack

/-!
A seed can be entered at input or at a diagnostic continuation.
All visits in one record use a single uninterrupted physical
trajectory and an uninterrupted local reader.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Rebound
open Stop (detector)

structure Record where
  epoch : Nat
  c : State
  j : Int
  row : Row

def input (x y : Nat) : Record := ⟨0,root x y,0,code.row (Growth.input x y)⟩
def Record.rowAt (r : Record) (t : Nat) := run r.row (t-r.epoch)
def Record.see (r : Record) (t : Nat) := watch (mark r.c.pc r.j) r.row (t-r.epoch)

structure Seen (r : Record) (t : Nat) (c : State) (j : Int) : Prop where
  started : r.epoch≤t
  source : ∃k,iterateSource single r.c k=c
  station : r.see t=mark c.pc j
  current : At c j (r.rowAt t)
  prior : ∀k<t-r.epoch,¬detector.fires (run r.row k)

variable {r : Record} {t k : Nat} {c c' : State} {j j' : Int}

theorem Record.later (h : r.epoch≤t) (k : Nat) :
    r.rowAt (t+k)=run (r.rowAt t) k := by
  rw [Record.rowAt,Record.rowAt,←run_add,show t+k-r.epoch=t-r.epoch+k by omega]

theorem Record.tick (h : r.epoch≤t) (k : Nat) :
    r.see (t+k)=watch (r.see t) (r.rowAt t) k := by
  rw [Record.see,Record.see,Record.rowAt,show t+k-r.epoch=t-r.epoch+k by omega,plus]

private theorem last_step (c : State) (k : Nat) :
    iterateSource single c (k+1)=single (iterateSource single c k) := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih => exact ih (single c)

theorem Seen.step (v : Seen r t c j) (l : c.pc≠.stop) (e : single c=c')
    (g : Follows c.pc j (r.rowAt t) c'.pc j' k) :
    Seen r (t+k) c' j' := by
  have m := v.started
  obtain ⟨u,b,a,h,s⟩ := v.current.advance (fun w => l ((live _).mp w))
  rw [e] at a h
  refine ⟨by omega,?_,?_,?_,?_⟩
  · obtain ⟨n,p⟩ := v.source
    exact ⟨n+1,by rw [last_step,p,e]⟩
  · rw [Record.tick m,v.station,g.actual.1]
  · obtain ⟨d,p,f⟩ := a
    obtain ⟨q,o,w⟩ := g
    rw [p] at o
    cases o
    rw [Record.later m,←w,f]
    exact h
  obtain ⟨d,p,_⟩ := a
  obtain ⟨q,o,_⟩ := g
  rw [p] at o
  cases o
  intro n b
  by_cases i : n<t-r.epoch
  · exact v.prior n i
  rw [show n=t-r.epoch+(n-(t-r.epoch)) by omega,run_add]
  exact s _ (by omega)

theorem Seen.gap (v : Seen r t c j) (g : Follows c.pc j (r.rowAt t) c'.pc j' k)
    {n : Nat} (a : 0<n) (b : n<k) : (r.see (t+n)).wait.val≠0 := by
  rw [Record.tick v.started,v.station]
  exact g.actual.2 _ a b

theorem opened (x y : Nat) : Seen (input x y) 0 (root x y) 0 := by
  refine ⟨by exact Nat.zero_le _,⟨0,rfl⟩,rfl,?_,fun i h => by omega⟩
  change At (root x y) 0 (code.row (Growth.input x y))
  rw [encoded];exact .start _ _

theorem startRow (x y : Nat) (t : Nat) : (input x y).rowAt t=run (seed x y) t := by
  rw [Record.rowAt,input]
  dsimp only
  rw [encoded,Nat.sub_zero]

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Rebound
