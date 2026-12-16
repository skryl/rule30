import Rule30.CompassBellApertureSevenSoundPortRivetReefVerdict

/-! A seventeen-cell prefix verifier. At every step both values
of the first unknown eastern bit are checked. A lock at the end
of a prefix suffices for permanent silence. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Reef

def Band (x : Row) (s : List Nat) := ∃z∈s,Has x 1 17 z
def update (p z : Nat) (a : Bool) :=
  evolve (Plan.Packed.join 1 1 (Canal.clock p).toNat
    (Plan.Packed.join 1 17 z a.toNat)) 1%2^17
def Edge (p : Nat) (s u : List Nat) :=
  ∀z∈s, (Canal.clock p=false → z.testBit 0=false) ∧
    ∀a : Bool,update p z a∈u

instance (p : Nat) (s u : List Nat) : Decidable (Edge p s u) := by
  unfold Edge
  infer_instance

private theorem atom (x : Row) (i : Int) : Has x i 1 (x i).toNat := by
  intro j l
  rw [show j=0 by omega,Int.natCast_zero,Int.add_zero]
  cases x i <;> decide

variable {x : Row} {s u : List Nat} {p k z : Nat}

theorem transition (h : Lower x 0 p) (a : Band x s) (e : Edge p s u) :
    ¬hit x 0 ∧ Lower (Rule30.step x) 0 (p+1) ∧ Band (Rule30.step x) u := by
  obtain ⟨v,f,b⟩ := a
  obtain ⟨m,n⟩ := e v f
  have d : ¬hit x 0 := by
    rintro ⟨l,r⟩
    exact Bool.false_ne_true ((m (h.current.symm.trans l)).symm.trans
      ((b 0 (by decide)).trans r))
  refine ⟨d,h.next d,_,n (x (1+↑(17:Nat))),?_⟩
  have c := atom x 0
  rw [h.current] at c
  have y := ((c.append (b.append (atom x _))).after (m:=17) 1 (by decide))
  intro i l
  rw [update,Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and]
  exact y i l

theorem walk (S : Nat → List Nat) (h : Lower x 0 p) (a : Band x (S 0))
    (v : ∀i<k,Edge (p+i) (S i) (S (i+1))) :
    trace x 0 p k ∧ Band (run x k) (S k) := by
  have nav (i : Nat) (l : i≤k) : Lower (run x i) 0 (p+i) ∧ Band (run x i) (S i) := by
    induction i with
    | zero => exact ⟨h,a⟩
    | succ i ih =>
      obtain ⟨u,g⟩ := ih (by omega)
      exact (transition u g (v i l)).2
  obtain ⟨e,g⟩ := nav k (by omega)
  refine ⟨⟨?_,e⟩,g⟩
  intro i l
  obtain ⟨m,n⟩ := nav i (by omega)
  exact ⟨m,(transition m n (v i l)).1⟩

theorem Band.face (h : Band x s) (g : ∀v∈s,v%2^4=z) : Has x 1 4 z := by
  obtain ⟨v,a,b⟩ := h
  intro i l
  rw [←g _ a,Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and]
  exact b i (by omega)

theorem Band.lock (h : Band x s) (u : Lower x 0 p) (g : ∀v∈s,v%2^11∈safe (p%13)) :
    Locked x 0 p := by
  obtain ⟨v,a,b⟩ := h
  refine ⟨u,_,g _ a,?_⟩
  intro i l
  rw [Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and]
  exact b i (by omega)

theorem safePath (h : trace x 0 p k) (g : Locked (run x k) 0 (p+k)) :
    ∀t,¬hit (run x t) 0 := by
  intro t
  by_cases u : t<k
  · exact (h.1 _ u).2
  rw [show t=k+(t-k) by omega,run_add]
  exact g.forever 0 (t-k)

theorem quietOf (h : Ready x) (g : ∀t,¬hit (run x t) 0) : Quiet x ∧ Steady x := by
  rcases h.cases with a|⟨_,_,v⟩
  · exact a
  exact False.elim (g _ v.arrival.1)

end Reef

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
