import Rule30.LampEchoTable

/-!
Between the two single-site tests the physical run has no edits.
Choosing the values already present recovers the original trajectory,
including the whole eastern suffix and the unbounded western rail.
-/
namespace Rule30.Quick.LampEcho

set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 11000

def incoming (b : Bool) (u : Nat) := run (input b u) 4274
def front (b : Bool) (u : Nat) (s : Bool) := run (set (incoming b u) 20 s) 45
def stored (b : Bool) (u : Nat) (s : Bool) := run (front b u s) 8
def back (b : Bool) (u : Nat) (s v : Bool) := run (set (stored b u s) 1 v) 16

theorem initial (b : Bool) (u : Nat) (i : Int) : input b u i=
    if i=923 then b else input false u i := by
  by_cases h : i=923
  · rw [input,LampRelay.raw,if_neg (show i≠LampRelay.first 0 14 by rw [h];decide),
      if_pos (show i=LampRelay.second 0 14 by rw [h];decide),if_pos h]
  have j : i≠LampRelay.second 0 14 := by change i≠923;exact h
  rw [input,input,LampRelay.raw 0 14 true b,LampRelay.raw 0 14 true false,
    if_neg j,if_neg j,if_neg h]

variable (b : Bool) (u : Nat) (s v : Bool)

theorem early : incoming b u=state 3 (tap (memory b u)) := by
  rw [incoming,show 4274=4263+(8*1+3) by decide,current]
  exact (LampRelay.ready 0 14 true b u).phase 1 3 (by decide)

theorem present : incoming b u 20=b := by
  rw [early]
  exact (check b false false u).1

theorem frontRow : front b u s=row (first (memory b u) s) := by
  have h := (check b s false u).2.1
  rw [front,early,show (20:Int)=1+↑(19:Nat) by decide,replace]
  exact motion h

theorem active : Pace.Active (first (memory b u) s) := by
  obtain ⟨a,c,d,_⟩ := (check b s false u).2.2.1
  exact ⟨⟨c.trans a.symm,fun _ => d⟩,a⟩

theorem storedRow : stored b u s=row (write (memory b u) s) := by
  rw [stored,frontRow,(active b u s).1.pass];rfl

theorem writes : stored b u s 1=s ∧ stored b u s 2=s ∧ stored b u s 4=s := by
  obtain ⟨a,c,_,e,_⟩ := (check b s false u).2.2.2.1
  rw [storedRow]
  exact ⟨a,c,e⟩

theorem backRow : back b u s v=row (second (memory b u) s v) := by
  have h := (check b s v u).2.2.2.2.1
  rw [back,storedRow,row,show (1:Int)=1+↑(0:Nat) by decide,replace]
  exact motion h

theorem frontFree : front b u b=run (input b u) 4319 := by
  have e : set (incoming b u) 20 b=incoming b u := by
    simpa only [present] using setSite (incoming b u) 20
  rw [front,e,incoming,←run_add]

theorem storedFree : stored b u b=run (input b u) 4327 := by
  rw [stored,frontFree,←run_add]

theorem backFree : back b u b b=run (input b u) 4343 := by
  have w := (writes b u b).1
  have e : set (stored b u b) 1 b=stored b u b := by
    simpa only [w] using setSite (stored b u b) 1
  rw [back,e,storedFree,←run_add]

end Rule30.Quick.LampEcho
