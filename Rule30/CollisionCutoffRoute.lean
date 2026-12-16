import Rule30.CollisionCutoffClock

/-! A duration comparison at one physical site. On delayed
programs the last guard is still transmitting its quiet clock at
the scheduled time. All programs share a fixed phase-one start. -/
namespace Rule30.Collision.Cutoff
open Packet Plan.Packed Ruler Weighted
open Chain (Pair)
open Address (blank)
open HiddenTile (Strip)
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

def due (T : Nat) := T+96*Index.guards T
def port (T : Nat) : Int := 12-↑(due T)
def raw (T : Nat) (cs : List Op) := Index.load T cs []

variable {T k : Nat} {cs : List Op}

theorem origin (T : Nat) (cs : List Op) :
    atEnd (Index.origin T cs-↑(cells cs)) (Index.guards T)=port T := by
  unfold atEnd Index.origin port due
  omega

theorem loaded (T : Nat) (cs : List Op) :
    Route.Tape (raw T cs) (Index.origin T cs) (guards (Index.guards T)) cs ∧
    Has (raw T cs) (Index.origin T cs) 16 (trit.state 1) := by
  unfold raw Index.load
  rw [show Index.tape T []=guards (Index.guards T) by simp [Index.tape,Index.memory,guards]]
  exact Route.prepare _ _ _ _

theorem multiple (cs : List Op) (q : Q) : duration q cs%12=0 := by
  induction cs generalizing q with
  | nil => rfl
  | cons c cs ih =>
    rw [duration]
    have := ih (act c q)
    omega

theorem protectedPair (finish : result 1 cs=1) (time : duration 1 cs=T+60*k)
    (enough : 60*k≤T) (t : Nat) (l : t≤due T) :
    Strip (frame (raw T cs) t) (port T) 2 (clock t) := by
  obtain ⟨h,g⟩ := loaded T cs
  by_cases a : t<duration 1 cs
  · rw [←origin T cs]
    apply cold (Route.base h)
    unfold Index.guards
    omega
  obtain ⟨e,b⟩ := Route.execute h (quiet _) g
  rw [finish] at b
  let s := t-duration 1 cs
  have p := passage e (by exact b) s (by unfold s;unfold due at l;omega) (by unfold Index.guards;omega)
  have m := multiple cs 1
  intro i v
  have z := p i v
  have add : duration 1 cs+s=t := by unfold s;omega
  have eq : atEnd (Index.origin T cs+↑(duration 1 cs)-↑(cells cs)) (Index.guards T)+↑i+↑s=
      port T+↑i+↑t := by
    rw [←origin T cs]
    unfold atEnd
    omega
  rw [frame,←run_add,add,clock,show s%12=t%12 by omega,eq] at z
  exact z

private theorem samePrefix (u v : List Pair) (j i : Int) (l : j-156*↑u.length≤i) :
    Chain.prefixWord (u++v) j i=Chain.prefixWord u j i ∨ j≤i := by
  induction u generalizing j with
  | nil => exact Or.inr (by simpa using l)
  | cons p u ih =>
    rw [List.cons_append,Chain.prefixWord,Chain.prefixWord]
    dsimp only
    rw [List.length_cons] at l
    by_cases r : i<j-156
    · rw [if_pos r,if_pos r]
      exact Or.inl ((ih (j-156) (by omega)).resolve_right (by omega))
    rw [if_neg r,if_neg r]
    exact Or.inl rfl

private theorem sameBits (u v : List Pair) (cs : List Op) (j i : Int)
    (l : j-↑(cells cs)-156*↑u.length≤i) (r : i<j) :
    Route.bits (u++v) cs j i=Route.bits u cs j i := by
  induction cs generalizing j with
  | nil =>
    rw [cells] at l
    exact (samePrefix u v j i (by omega)).resolve_right (by omega)
  | cons c cs ih =>
    rw [Route.bits,Route.bits]
    dsimp only
    rw [cells] at l
    split
    · exact ih _ (by omega) (by omega)
    rfl

theorem above (T : Nat) (cs : List Op) (v : List Bool) (i : Int) (l : port T≤i) :
    Index.load T cs v i=raw T cs i := by
  unfold raw Index.load Route.load
  split
  · rw [show Index.tape T []=guards (Index.guards T) by simp [Index.tape,Index.memory,guards],
      show Index.tape T v=guards (Index.guards T)++Index.memory v by rfl]
    apply sameBits
    · rw [guards,List.length_replicate]
      rw [←origin T cs,atEnd] at l
      exact l
    assumption
  rfl

theorem first (finish : result 1 cs=1) (time : duration 1 cs=T+60*k) (enough : 60*k≤T)
    (t : Nat) (l : t≤due T) :
    alarm (run (raw T cs) t) 12 ↔ t=due T ∧ k=0 := by
  let u := List.replicate k false
  have a : u.length=k := List.length_replicate
  obtain ⟨⟨yes,no⟩,_⟩ := Index.select T cs u [] finish (by omega) (by omega)
  have e : Index.tick T u.length=due T+156*k := by rw [Index.tick,due,a]
  rw [e] at yes no
  have same (i : Nat) : run (Index.load T cs (u++[])) t (12+↑i)=run (raw T cs) t (12+↑i) := by
    apply light_cone
    intro j h _
    exact above _ _ _ _ (by unfold port;omega)
  constructor
  · intro z
    have f : alarm (run (Index.load T cs (u++[])) t) 12 :=
      fun i r => (z i r).trans (same i).symm
    have h : ¬t<due T+156*k := fun b => no _ b f
    omega
  rintro ⟨rfl,rfl⟩ i h
  rw [show due T+156*0=due T by omega] at yes
  exact (yes i h).trans (same i)

end Rule30.Collision.Cutoff
