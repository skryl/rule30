import Rule30.CompassQueueStationTravel

/-!
The final generated one has a specific origin in a Queue append
command. Its old terminal was found by the preserved search. The
selected tap later clears in the pop test of that generated head.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Station.Choice
open Pulse (Word)
open Ruler (frame)

def arm (x : Row) (s j : Nat) :=
  ∃ m t l w u, Travel repeatOne x m t ∧
    Event repeatOne.size (data repeatOne).length (q.after x t) false
      (cost repeatOne l true w) ∧
    q.Pop (q.after x t) l (some true) (skip l true) ∧
    q.Search (q.after (q.after x t) (skip l true)) j u ∧
    limit (l+3) w=j ∧ s+t+skip l true+u=2^(j+2)

theorem issue {x : Row} {s j l t m : Nat} {w : Word} (p : Travel repeatOne x m t)
    (h : Same q (j+2) (q.after x t) (q.deck l (true::w)))
    (a : s+t=launch l (true::w)) (b : limit (l+3) w=j) :
    arm x s j := by
  have e := (Same.command (p:=repeatOne) (j:=l) (b:=true) (w:=w) h (by omega)).1
  have g := h.later (skip l true)
  rw [q.advance] at g
  obtain ⟨u,f,d⟩ := q.search (l+3) w
  rw [b] at f d
  exact ⟨m,t,l,w,u,p,e,h.pop (by unfold limit at b;omega) (q.one ..),
    g.found (Nat.le_refl _) f,b,by rw [a,pop,d]⟩

theorem origin (a b r : Nat) :
    arm (localBoard a b r true) (launch 0 (tape a b true)) (slot a b r) := by
  cases r with
  | zero =>
    obtain ⟨s,h,g,e⟩ := pass a (true::zeros b) (available a b 0 true)
      (by unfold k slot;omega)
    exact issue h g e (by simp only [limit,zeros,List.length_replicate,slot];omega)
  | succ r =>
    obtain ⟨s,h,g,e⟩ := consume a b true (available a b (r+1) true) (by unfold k slot;omega)
    obtain ⟨t,u,v,d⟩ := again (j:=slot a b 0) r g (by unfold k slot;omega)
    rw [←q.plus] at v
    apply issue (h.join u) v
    · rw [←Nat.add_assoc,e,show out true=[true] by rfl,d]
    simp only [limit,slot,List.length_nil]
    omega

def sample (a b r : Nat) (v : Bool) (t : Nat) :=
  run (placed a b r v) (q.P*t) (start (capture a b r)+↑(q.P*t))

theorem tapped (a b r : Nat) (v : Bool) (t : Nat) :
    sample a b r v t=q.after (localBoard a b r v) t (q.tap (k a b r)) := by
  rw [Panel.after,localBoard,atSite]
  change _=run _ _ (start _-q.tap (k a b r)+q.tap (k a b r)+_)
  rw [Int.sub_add_cancel]
  rfl

theorem level (a b r : Nat) (v : Bool) (t : Nat) :
    sample a b r v t=q.stream (launch 0 (tape a b v)+t) (q.tap (k a b r)) := by
  have e := (available a b r v).later t
  rw [Panel.deck,q.clock] at e
  rw [tapped]
  exact e.tap (Nat.le_refl _)

theorem popRead (a b r : Nat) :
    let x := localBoard a b r true
    let j := slot a b r
    ∃ t, Travel repeatOne x (a+b+1+r) t ∧
      q.Pop (q.after x t) j (some true) (skip j true) ∧
      launch 0 (tape a b true)+t+skip j true=2^(k a b r)*2 ∧
      sample a b r true (t+skip j true)=false := by
  obtain ⟨t,u,g,d⟩ := loop a b r
  dsimp only
  have f : launch 0 (tape a b true)+t+skip (slot a b r) true=2^(k a b r)*2 := by
    rw [d,pop,vacant,k,Nat.pow_succ]
  refine ⟨t,u,g.pop (Nat.le_refl _) (q.one ..),f,?_⟩
  rw [level,←Nat.add_assoc,f,q.active];decide

end Rule30.Rotor.Front.Pair.Compass.Queue.Station.Choice
