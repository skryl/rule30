import Rule30.CompassBellApertureSevenOctoRead

namespace Rule30.Watched.Control.Seven.Edge.Octo

def reader (g : Gate) := FeedRail.rewind (pulses g) terminal
def initial (N : Nat) (g : Gate) (s : State) :=
  paste (delayRail (reader g) 0 (time N)) (flight N s)

theorem routes {x : Nat} (g : Gate) (s : State) (m : Match x (word s) (span s)) :
    ∃ y,y.testBit 0=eval g s ∧ Gap (build (reader g) x) 40 (build terminal y) := by
  obtain ⟨l,v⟩ := traceSound m (checked g s)
  have z := travelBits terminal l
  rw [show (pulses g).length=40 by simp [pulses]] at z
  exact ⟨_,v,z⟩

theorem choice {x y : Row} {d : Nat} (g : Gate) (s : State)
    (a : Gap x d (paste (reader g) y)) (h : Prefix y (span s) (word s)) :
    Result x (eval g s) (d+40) := by
  have v : Match (capture y 64) (word s) (span s) := by
    have p : span s≤64 := (show ∀ r : State,span r≤64 by decide +kernel) s
    intro i l
    rw [captured _ _ _ (by omega),h i l]
  have w := finishAt (s:=y) (by decide) (routes g s v)
  rw [Result] at w ⊢
  split
  · rename_i z;rw [if_pos z] at w;exact a.completes w
  rename_i z;rw [if_neg z] at w
  exact fun u => w (a.eventual.mp u)

variable {N : Nat}

theorem normal (u : 6≤N) (g : Gate) (s : State) :
    Gap (initial N g s) (time N) (paste (reader g) (run (flight N s) (time N))) :=
  prelude _ (d:=0) ready (quiet (by omega) s)

theorem ordinary (u : 6≤N) (g : Gate) (s : State) :
    Result (initial N g s) (eval g s) (time N+40) :=
  choice g _ (normal u g s) (information u s)

theorem exposed (u : 6≤N) (g : Gate) (s : State) {d : Nat} (h : d≤time N) :
    run (initial N g s) d=paste (delayRail (reader g) d (time N-d)) (run (flight N s) d) := by
  let r := delayRail (reader g) d (time N-d)
  have v : initial N g s=paste (delayRail r 0 d) (flight N s) := by
    unfold initial r
    exact congrArg (fun w => paste w (flight N s))
      (by simpa only [Nat.zero_add,Nat.add_sub_of_le h]
        using Duet.Loop.delay_add (reader g) 0 d (time N-d))
  have e := prelude r (d:=0) (s:=flight N s) (n:=d) ready
    (fun i l => quiet (N:=N) (by omega) s i (by omega))
  rw [v];exact e.eq

theorem recurrent {n : Nat} (u : 6≤n) (v : n≤N) (g : Gate) (s : State) (k : Port) :
    run (initial N g s) (time n) (position (N-n) k)=signal s k := by
  have a : 1<position (N-n) k := by
    have := (coded k s).1
    simp only [position,Nat.mul_zero,Nat.zero_add] at this ⊢;omega
  have y := movedCode u (N-n) s k
  rw [Nat.add_sub_of_le v] at y
  rw [exposed (by omega) g s (by unfold time;omega),paste,if_neg (by omega),y]

end Rule30.Watched.Control.Seven.Edge.Octo
