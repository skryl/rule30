import Rule30.PortRemoteChain

/-!
A causal check for the launch of a write chain. In a separate copy,
invert one site immediately after the first NAND write. This exchanges
which remote bit supplies the initial address and preserves every command.
-/
namespace Rule30.PortWrite.Remote.Relay
open Packet PhaseReader PhaseReader.Memory.Route Strip
open HeadMux (Card)

/-- This is the only edit in the diagnostic orbit. -/
def edited (ds : List Card) (c d : Bool) :=
  toggle (run (seed ds false false c d) 14) (-↑(delay ds)-2)

/-- After 14 ticks, the rest of the journey takes N+84 ticks. -/
def other (ds : List Card) (c d : Bool) :=
  atSite (run (edited ds c d) (delay ds+84)) (-15)

private def post (ds : List Card) (c d : Bool) :=
  run (arrival ds false false c d) 14

private def snapshot (ds : List Card) :=
  toggle (run (near ds false false) 14) (-2)

variable (ds : List Card) (c d : Bool)

private theorem clear_after (j : Int) (hj : 25<j) : snapshot ds j=false := by
  rw [snapshot,toggle,if_neg (by omega)]
  have e := Cascade.ahead _ _ (clear ds false false) 14 (25-j) (by omega)
  rwa [Cascade.frame,show 11+↑(14:Nat)-(25-j)=j by omega] at e

private theorem earlier (k : Int) (hi : k<delay ds-2) :
    edited ds c d k=snapshot ds (delay ds+k) := by
  have e : run (initial ds false false c d) 14 (delay ds+k)=
      run (near ds false false) 14 (delay ds+k) := by
    apply light_cone
    intro j _ h
    exact if_pos (by omega)
  simp only [edited,snapshot,toggle,seed,PhaseReader.shift,e,
      show k= -(delay ds:Int)-2 ↔ delay ds+k= -2 by omega]

/-- The entire cone for the output and remaining program sees the
ordinary meeting with just one bit inverted. -/
private theorem isolated (i : Int) (lo : -98-↑(width ds)≤i) :
    run (edited ds c d) (delay ds) i=toggle (post ds c d) (-2) i := by
  by_cases below : i < -2
  · have e : run (edited ds c d) (delay ds) i=
        run (snapshot ds) (delay ds) (delay ds+i) := by
      rw [← PhaseReader.shift]
      apply light_cone
      intro k _ h
      exact earlier ds c d k (by omega)
    have q := return_delay ds (p:=26) (fun j hj => clear_after ds j (by omega)) i
      (by unfold span;omega)
    rw [e,q,snapshot,post,toggle,toggle,if_neg (by omega),if_neg (by omega)]
    apply light_cone
    intro j left right
    exact (returns ds false false c d j (by omega) (by omega)).symm
  have h := toggle_edge (run (seed ds false false c d) 14) (-(delay ds:Int)-2) (delay ds)
  rw [← run_add,Nat.add_comm 14,run_add,show -(delay ds:Int)-2+delay ds= -2 by omega] at h
  rw [toggle]
  split
  · subst i
    exact h.1
  exact h.2 _ (by omega)

private theorem predicted (i : Int) (lo : -↑(24*ds.length:Nat)≤i) :
    other ds c d i=run (toggle (post ds c d) (-2)) 84 (-15+i) := by
  rw [other,atSite,run_add]
  apply light_cone
  intro j l _
  exact isolated ds c d j (by unfold width;omega)

private theorem word :
    Has (post ds c d) (-98) 169 (evolve (collision false false c d) 14) :=
  (meets ds false false c d).after 14 (by decide)

private theorem read : other ds c d 1=(!c) := by
  let z := evolve (collision false false c d) 14
  have h : Has (toggle (post ds c d) (-2)) (-98) 169 (z ^^^ 2^96) := by
    intro i hi
    rw [Nat.testBit_xor,Nat.testBit_two_pow,toggle,← word ds c d i hi]
    by_cases same : i=96
    · subst i
      simp [z]
    simp [z,same,Ne.symm same,show (-98:Int)+i≠ -2 by omega]
  have check (u v : Bool) :
      (evolve (evolve (collision false false u v) 14 ^^^ 2^96) 84).testBit 0=(!u) := by
    decide +revert +kernel
  rw [predicted ds c d 1 (by omega)]
  exact (h.after (m:=1) 84 (by decide) 0 (by decide)).symm.trans (check c d)

/-- Six instruction blocks remain at the time of the second write. -/
private def suffix := 0xaa5d9a4ceb7522d18701be34

private theorem untouched (i : Int) (lo : -↑(24*ds.length:Nat)≤i) (hi : i≤0) :
    other ds c d i=board ds false false c d i := by
  have pre : Has (post ds c d) (-98) 96 suffix := by
    apply (word ds c d).replace (by decide)
    cases c <;> cases d <;> decide +kernel
  have q := (Strip.sound pre (w:=0) (z:=0) (bs:=cuts 3) (by decide +kernel)).2
    (toggle (post ds c d) (-2))
    (fun j hj => (if_neg (by omega)).symm) (i-99) (by omega)
  rw [front,front,show elapsed (cuts 3)=84 by decide,show i-99+↑(84:Nat)= -15+i by omega] at q
  rw [predicted ds c d i lo,← q,board,atSite,run_add,show 98=14+84 by decide,run_add]
  rfl

/-- The unedited orbit starts with !D, the edited one starts with !C.
Both have exactly the same pending program of any prescribed length. -/
theorem intervention :
    Start (board ds false false c d) ds (!d) ∧ Start (other ds c d) ds (!c) := by
  have h := handoff ds false false c d
  refine ⟨h,(untouched ds c d 0 (by omega) (by omega)).trans h.zero,read ds c d,?_⟩
  intro i lo hi
  rw [untouched ds c d i lo (by omega)]
  exact h.commands i lo hi

theorem intervention_chain (i : Nat) (hi : i<ds.length) :
    Event (other ds c d) i (HeadMux.card ds i) (HeadMux.address (!c) ds i) :=
  (intervention ds c d).2.run i hi

end Rule30.PortWrite.Remote.Relay
