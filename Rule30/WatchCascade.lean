import Rule30.WatchThird

/-!
A complete three-input circuit. The first decoder computes a XOR b.
The second receives this result and c. Both transfers are physical
and successful for any pending continuation and any old right word.
-/
namespace Rule30.Watched.Control.Store.Replay.Dual.Third

open Gates (Op result)

def circuit (g : Op) (a b c : Bool) (cs : List Nat) (w : Nat) :=
  input (setup a b++(commands g c++cs)) w

def answer (g : Op) (a b c : Bool) (w : Nat) :=
  finalWord g c (origin a b w)

def time (g : Op) := 5600+duration g

theorem complete (g : Op) (a b c : Bool) (cs : List Nat) (w : Nat) :
    Held (answer g a b c w) (result g (a ^^ b) c) ∧
    Gap (circuit g a b c cs w) (time g) (input cs (answer g a b c w)) := by
  obtain ⟨p,t⟩ := prepare a b (commands g c++cs) w
  obtain ⟨u,v⟩ := evaluate p g c cs
  exact ⟨u,t.trans v⟩

theorem physical (g : Op) (a b c : Bool) (cs : List Nat) (w : Nat) :
    let s := circuit g a b c cs w
    run s 5600 2=(a ^^ b) ∧ run s 5600 10=(!a) ∧ run s 5600 (-5)=c ∧
    run s 5700 2=(!(run s 5600 2 && run s 5600 (-5))) ∧
    run s 5800 2=false ∧ run s 5800 86=run s 5700 2 ∧
    run s 5800 203=run s 5600 2 ∧ run s 5800 242=run s 5600 10 ∧
    run s (time g) 2=result g (run s 5600 2) (run s 5600 (-5)) := by
  obtain ⟨p,t⟩ := prepare a b (commands g c++cs) w
  obtain ⟨i,j⟩ := p.bits (commands g c++cs)
  obtain ⟨k,v,x,y,z,u,_⟩ := midway p g c cs
  obtain ⟨h,m⟩ := complete g a b c cs w
  dsimp only
  rw [m.eq,stored _ h]
  dsimp only [circuit]
  rw [show 5700=5600+100 by decide,show 5800=5600+200 by decide,
    run_add,run_add,t.eq,i,j,k,v,x,y,z,u]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem compute (g : Op) (a b c : Bool) (ops : List Instruction)
    (cs : List Nat) (w : Nat) (r : runs ops (result g (a ^^ b) c)) :
    Held (memory ops (answer g a b c w)) (values ops (result g (a ^^ b) c)) ∧
    Gap (circuit g a b c (train ops cs) w) (time g+100*ops.length)
      (input cs (memory ops (answer g a b c w))) := by
  obtain ⟨h,k⟩ := complete g a b c (train ops cs) w
  obtain ⟨s,t⟩ := continuation ops cs h r
  exact ⟨s,k.trans t⟩

theorem report_at (g : Op) (a b c : Bool) (w : Nat) :
    let s := circuit g a b c probe w
    if result g (a ^^ b) c then First s (time g+1) else ¬ alarm.eventually s := by
  dsimp only
  obtain ⟨h,k⟩ := complete g a b c probe w
  cases e : result g (a ^^ b) c <;> rw [e] at h
  · exact mt k.eventual.mp (skip h.value)
  exact k.completes (take h.value)

theorem parity3 (a b c : Bool) (w : Nat) :
    let s := circuit 6 a b c probe w
    run s 6200 2=(a ^^ b ^^ c) ∧
    (if a ^^ b ^^ c then First s 6201 else ¬ alarm.eventually s) := by
  have v : result 6 (a ^^ b) c=(a ^^ b ^^ c) := by
    cases a <;> cases b <;> cases c <;> decide +kernel
  have t : time 6=6200 := by decide
  have h := report_at 6 a b c w
  obtain ⟨p,k⟩ := complete 6 a b c probe w
  rw [v,t] at h
  dsimp only
  refine ⟨?_,h⟩
  rw [←t,k.eq,stored _ p,v]

end Rule30.Watched.Control.Store.Replay.Dual.Third
