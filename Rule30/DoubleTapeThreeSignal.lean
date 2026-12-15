import Rule30.DoubleTapeThreeInterval

/-!
Exact all-tick recognition of visits to trit zero. The source has a
read-only instruction stream, a position and one mutable trit. All
duration bounds may be chosen before compiling the tape. Arbitrary
exterior cells outside the finite observation cone are permitted.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Safe
set_option Elab.async false

abbrev Source := Nat × State

def step (p : Cycle.Stream) (s : Source) : Source := (s.1+1,(p s.1).next s.2)
def done (s : Source) := s.2=0

variable {p : Cycle.Stream} {m n i j t : Nat} {x y : Row} {q : State}

def simulation (h : fits m p) : Simulation (step p) done (alarm (3*m)) where
  Rel s x := Site m p s.1 x s.2
  finish := by
    intro s x a b
    exact ⟨0,a.here.hits.mpr b⟩
  advance := by
    intro s x a b
    exact ⟨period m p s.1,by unfold period wait;omega,a.step.2,
      fun _ lt z => b ((a.exact h lt).mp z).2⟩

theorem correct (h : fits m p) (q : State) :
    Halts (step p) done (0,q) ↔ (alarm (3*m)).eventually (input m p q) :=
  (simulation h).correct (start m p q)

theorem Site.execute (h : Site m p 0 x q) (i : Nat) :
    Site m p i (run x (clock m p i)) (Cycle.state p q i) := by
  induction i with
  | zero => exact h
  | succ i ih => rw [clock,run_add,Cycle.state];exact ih.step.2

theorem later (m : Nat) (p : Cycle.Stream) (n : Nat) : n≤clock m p n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => rw [clock,period,wait];omega

theorem Site.exact_time (h : Site m p 0 x q) (b : fits m p) (t : Nat) :
    (alarm (3*m)).fires (run x t) ↔ ∃ i, t=clock m p i ∧ Cycle.state p q i=0 := by
  constructor
  · intro a
    have interval (n : Nat) (le : t<clock m p n) :
        ∃ i, t=clock m p i ∧ Cycle.state p q i=0 := by
      induction n with
      | zero => rw [clock] at le;omega
      | succ n ih =>
        by_cases early : t<clock m p n
        · exact ih early
        rw [clock] at le
        have v := (h.execute n).exact b (t:=t-clock m p n) (by omega)
        rw [←run_add,show clock m p n+(t-clock m p n)=t by omega] at v
        obtain ⟨e,f⟩ := v.mp a
        exact ⟨n,by omega,f⟩
    exact interval (t+1) (later _ _ _)
  rintro ⟨i,rfl,e⟩
  exact (h.execute i).here.hits.mpr e

theorem exact_time (b : fits m p) (q : State) (t : Nat) :
    (alarm (3*m)).fires (run (input m p q) t) ↔
      ∃ i, t=clock m p i ∧ Cycle.state p q i=0 :=
  (start m p q).exact_time b t

theorem arithmetic (h : Site m p 0 x q) {d : Debit} (e : p i=.debit d) :
    let r := run x (clock m p i+wait m)
    d.Trace r (Cycle.state p q i) ∧
    Three.read (run x (clock m p (i+1)))=d.dispatch (d.number.state (d.choose (Three.read r))) := by
  have a := h.execute i
  have u := a.step.1
  rw [e] at u
  dsimp only
  rw [run_add,a.leave.2.readout,(h.execute (i+1)).2.readout,Cycle.state,e]
  exact ⟨u,rfl⟩

def Patch (m : Nat) (p : Cycle.Stream) (q : State) (n : Nat) (x : Row) :=
  ∀ i : Int, -2-↑(size (3*m))-↑(clock m p n)≤i → i<40 → x i=input m p q i

theorem Patch.complete (h : Patch m p q n x) :
    ∃ y, Site m p 0 y q ∧ ∀ i : Int,
      -2-↑(size (3*m))-↑(clock m p n)≤i → x i=y i := by
  let y : Row := fun i => if i< -2 then input m p q i else x i
  refine ⟨y,⟨?_,(start m p q).2.window ?_⟩,?_⟩
  · intro j hi
    rw [shift,show y (j+ -2)=input m p q (j+ -2) from if_pos (by omega)]
    exact (start m p q).1 j hi
  · intro i lo hi
    exact (if_neg (by omega) : y i=x i).trans (h _ (by omega) hi)
  intro i lo
  unfold y
  split
  · exact h _ lo (by omega)
  rfl

private theorem copy {k : Nat} (a : Here k y 0)
    (e : ∀ i : Int, -2-↑(size k)≤i → x i=y i) : Here k x 0 := by
  refine ⟨?_,a.2.copy (fun _ _ => e _ (by omega))⟩
  exact fun _ lo hi => (e _ (by omega)).trans (a.1 _ lo hi)

theorem Patch.finite (h : Patch m p q n x) (b : fits m p) (le : t≤clock m p n) :
    (alarm (3*m)).fires (run x t) ↔ ∃ i, t=clock m p i ∧ Cycle.state p q i=0 := by
  obtain ⟨y,a,e⟩ := h.complete
  have same (i : Int) (lo : -2-↑(size (3*m))≤i) : run x t i=run y t i := by
    have v := Ruler.same e t (i-↑t) (by omega)
    rwa [Ruler.frame,Ruler.frame,Int.sub_add_cancel] at v
  rw [←a.exact_time b,hit,hit]
  exact ⟨fun v => copy v (fun _ i => (same _ i).symm),fun v => copy v same⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Safe
