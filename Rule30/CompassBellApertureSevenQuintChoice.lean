import Rule30.CompassBellApertureSevenQuintEditRun

namespace Rule30.Watched.Control.Seven.Edge.Quint

def pulses (g : Gate) := (List.range 44).map (fun i => (program g).testBit i)
def reader (g : Gate) := FeedRail.rewind (pulses g) terminal
def initial (N : Nat) (g : Gate) (a b z : Bool) :=
  paste (delayRail (reader g) 0 (time N)) (flight N a b z)

theorem routes {x : Nat} (g : Gate) (s : State) (e : x%2^span s=word s) :
    ∃ y,y.testBit 0=eval g s ∧ Gap (build (reader g) x) 44 (build terminal y) := by
  obtain ⟨l,v⟩ := Motion.sound (x:=x) (p:=⟨span s,[word s]⟩)
    (List.mem_singleton.mpr e) (checked g s)
  have t : (pulses g).map Motion.Op.pulse=Motion.pulses 44 (program g) := by
    simp [pulses,Motion.pulses,Function.comp_def]
  rw [←t] at l v
  have k := Match.same (n:=1) (beq_iff_eq.mp v) 0 (by decide)
  rw [show (eval g s).toNat.testBit 0=eval g s by cases eval g s <;> rfl] at k
  have z := travelBits terminal l
  rw [show (pulses g).length=44 by simp [pulses]] at z
  exact ⟨_,k,z⟩

theorem choice {x y : Row} {d : Nat} (g : Gate) (s : State)
    (a : Gap x d (paste (reader g) y)) (h : Prefix y (span s) (word s)) :
    Result x (eval g s) (d+44) := by
  have v : capture y 64%2^span s=word s := by
    obtain ⟨p,q⟩ := (show ∀ r : State,span r≤64 ∧ word r%2^span r=word r by decide +kernel) s
    rw [←q]
    apply Match.clip
    intro i l
    rw [captured _ _ _ (by omega),h i l]
  have w := finishAt (s:=y) (by decide) (routes g s v)
  rw [Result] at w ⊢
  split
  · rename_i z;rw [if_pos z] at w;exact a.completes w
  rename_i z;rw [if_neg z] at w
  exact fun u => w (a.eventual.mp u)

variable {N : Nat}

theorem normal (u : 24≤N) (g : Gate) (a b z : Bool) :
    Gap (initial N g a b z) (time N) (paste (reader g) (run (flight N a b z) (time N))) :=
  prelude _ (d:=0) (ready (by have := (times a b z).1;omega)) (quiet (by omega) a b z)

theorem ordinary (u : 24≤N) (g : Gate) (a b z : Bool) :
    Result (initial N g a b z) (eval g (label a b z)) (time N+44) :=
  choice g _ (normal u g a b z) (information u a b z)

theorem exposed (u : 24≤N) (g : Gate) (a b z : Bool) :
    run (initial N g a b z) 443=paste (delayRail (reader g) 443 (time N-443))
      (run (flight N a b z) 443) := by
  let r := delayRail (reader g) 443 (time N-443)
  have v : initial N g a b z=paste (delayRail r 0 443) (flight N a b z) := by
    unfold initial r
    exact congrArg (fun w => paste w (flight N a b z))
      (by simpa only [Nat.zero_add,Nat.add_sub_of_le (show 443≤time N by unfold time;omega)]
        using Duet.Loop.delay_add (reader g) 0 443 (time N-443))
  have e := prelude r (d:=0) (s:=flight N a b z) (n:=443)
    (ready (by have := (times a b z).1;omega))
    (fun i l => quiet (N:=N) (by omega) a b z i (by unfold time;omega))
  rw [v];exact e.eq

theorem control (u : 24≤N) (g : Gate) (a b z : Bool) :
    run (initial N g a b z) 443 (site N)=signal a b z := by
  rw [exposed u,paste,if_neg (by unfold site;omega),generated (by omega)]

theorem revised (u : 24≤N) (g : Gate) (a b : Bool) :
    Result (intervene N (initial N g a b false)) (eval g 4) (time N-443+44) := by
  have e : intervene N (initial N g a b false)=paste (delayRail (reader g) 443 (time N-443))
      (intervene N (flight N a b false)) := by
    rw [intervene,exposed u]
    funext i
    by_cases h : i≤0
    · rw [flip,if_neg (by unfold site;omega),paste,if_pos h,paste,if_pos h]
    simp only [intervene,flip,paste,if_neg h]
  rw [e]
  refine choice g 4 ?_ (early (N:=N) (by omega) a b)
  apply prelude _ (unchanged (N:=N) (by omega) a b)
  intro i l
  exact (edited (N:=N) (by omega) a b).2 i
    (by unfold time at l;cases a <;> cases b <;> simp [due] <;> omega)

end Rule30.Watched.Control.Seven.Edge.Quint
