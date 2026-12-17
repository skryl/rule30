import Rule30.LampMissWrite

/-!
An opportunity is visible on the write row without observing site
five. Three western bits identify the clock phase. The other eleven
cells evaluate a fixed function. There is no time argument.
-/
namespace Rule30.Quick.LampMiss
open LampTwice (Output)
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

/-- Reconstruct the western half for the finite local test. -/
def model (u : Row) (t : Nat) : Row := fun i =>
  if i≤0 then wall t (-i).toNat else u i

def stamp (u : Row) (t : Nat) :=
  u (-4)=wall t 4 ∧ u (-5)=wall t 5 ∧ u (-6)=wall t 6

/-- The test concerns the next high gate and the operand that it
writes. The register bit of that operand is already known to be one. -/
def signal (b : Bool) (v : Row) :=
  (gate true).fires v ∧ (!step v 3 && !step v 4 && step v 5)=b

def probe (u : Row) (t : Nat) (b : Bool) := run (LampTwice.set u b) (7-t)

/-- Four possible phases. Each probe evaluates at most seven levels
of a Boolean circuit on the sampled cells. Neither uses the value
already at site five. -/
def socket (u : Row) (t : Nat) :=
  slot t ∧ stamp u t ∧ ∀ b, signal b (probe (model u t) t b)

def enabled (u : Row) := ∃ t, socket u t

def taps : List Int := [-6,-5,-4,1,2,3,4,6,7,8,9,10,11,12]

variable {u v : Row} {x t j : Nat}

private theorem cone (p : ∀ i : Int, i≤12 → u i=v i) (n : Nat) :
    ∀ i : Int, i+↑n≤12 → run u n i=run v n i := by
  induction n with
  | zero => exact fun i l => p i (by omega)
  | succ n ih =>
    intro i l
    rw [run,run,step,step,ih _ (by omega),ih _ (by omega),ih _ (by omega)]

theorem depends (p : ∀ i∈taps, u i=v i) (t : Nat) : socket u t ↔ socket v t := by
  refine and_congr_right fun s => ?_
  have l : 1≤t := by unfold slot at s;omega
  have g : stamp u t ↔ stamp v t := by
    rw [stamp,stamp,p (-4) (by decide),p (-5) (by decide),p (-6) (by decide)]
  refine and_congr g (forall_congr' fun b => ?_)
  have r : ∀ i : Int, i≤12 → LampTwice.set (model u t) b i=LampTwice.set (model v t) b i := by
    intro i a
    by_cases c : i=5
    · simp [LampTwice.set,c]
    by_cases d : i≤0
    · simp [LampTwice.set,c,model,d]
    rw [LampTwice.set,LampTwice.set,if_neg c,if_neg c,model,model,if_neg d,if_neg d]
    exact p i (by simp [taps];omega)
  have q : ∀ i : Int, 0≤i → i≤6 → probe (model u t) t b i=probe (model v t) t b i :=
    fun i _ a => cone r _ _ (by omega)
  rw [signal,signal,gate_iff,gate_iff]
  simp only [step]
  simp only [show (3:Int)-1=2 by decide,show (4:Int)-1=3 by decide,show (5:Int)-1=4 by decide,
    show (3:Int)+1=4 by decide,show (4:Int)+1=5 by decide,show (5:Int)+1=6 by decide]
  rw [q 0 (by decide) (by decide),q 1 (by decide) (by decide),q 2 (by decide) (by decide),
    q 3 (by decide) (by decide),q 4 (by decide) (by decide),q 5 (by decide) (by decide),
    q 6 (by decide) (by decide)]

theorem localTest (p : ∀ i∈taps, u i=v i) : enabled u ↔ enabled v :=
  exists_congr fun t => depends p t

/-- Either input can be offered to the very same test. -/
theorem independent (u : Row) (b : Bool) (t : Nat) :
    socket (LampTwice.set u b) t ↔ socket u t := by
  apply depends
  intro i a
  exact if_neg (by simp [taps] at a;omega)

theorem phase (s : slot t) (l : j<8) (x : Nat) :
    stamp (state j x) t ↔ j=t := by
  have a : ∀ i : Fin 8, ∀ k : Fin 8,
      (k.val=1 ∨ k.val=3 ∨ k.val=4 ∨ k.val=5) →
      ((wall i.val 4=wall k.val 4 ∧ wall i.val 5=wall k.val 5 ∧
        wall i.val 6=wall k.val 6) ↔ i.val=k.val) := by decide +kernel
  exact a ⟨j,l⟩ ⟨t,by unfold slot at s;omega⟩ s

theorem rejoin (h : Ready x) (s : slot t) (b : Bool)
    (f : (gate true).fires (atGate (row x) t b)) :
    ∃ y, step (atGate (row x) t b)=row y ∧ Pace.Active y := by
    have l : t≤7 := by unfold slot at s;omega
    let v := atGate (row x) t b
    change (gate true).fires v at f
    have c : ∃ z, v=state 7 z := by
      by_cases q : run (row x) t 5=b
      · unfold v atGate put
        rw [←q,LampTwice.unchanged,←run_add,show t+(7-t)=7 by omega,h.partial 7 (by decide)]
        exact ⟨_,rfl⟩
      unfold v atGate put
      rw [LampTwice.changed _ _ q]
      exact ⟨_,LampFifth.atSeven h 4 l⟩
    obtain ⟨z,g⟩ := c
    obtain ⟨d,e,r⟩ := (gate_iff _ _).mp f
    have p : step v=row (Watched.tick false z) := by
      rw [g,one _ _ (by rw [g,edge] at e;exact fun _ => e)]
      rfl
    refine ⟨_,p,?_⟩
    have a : (Watched.tick false z).testBit 0=true := by
      change row _ 1=true
      rw [←p]
      change localRule (v 0) (v 1) (v 2)=true
      rw [d,e,r];rfl
    have a' : (Watched.tick false z).testBit 1=true := by
      change row _ 2=true
      rw [←p]
      change localRule (v 1) (v 2) (v 3)=true
      rw [e,r];rfl
    exact ⟨⟨a'.trans a.symm,fun c => Bool.noConfusion (a.symm.trans c)⟩,a⟩

theorem check (h : Ready x) (s : slot t) (b : Bool) :
    signal b (atGate (row x) t b) ↔ Output (atGate (row x) t b) (b=true) := by
  let v := atGate (row x) t b
  have q {y : Nat} (e : step v=row y) (r : Pace.Active y) :
      (!step v 3 && !step v 4 && step v 5)=mark y := by
    rw [e,mark,r.2,Bool.true_and];rfl
  constructor
  · rintro ⟨f,m⟩
    obtain ⟨y,e,r⟩ := rejoin h s b f
    have g := (q e r).symm.trans m
    exact (LampTwice.output f e r).iff (by rw [g])
  intro p
  obtain ⟨y,e,r⟩ := rejoin h s b p.gateHigh
  have d := ((LampTwice.output p.gateHigh e r).alarm).symm.trans p.alarm
  exact ⟨p.gateHigh,(q e r).trans (by cases g : mark y <;> cases b <;> simp_all)⟩

theorem test (h : Ready x) (s : slot t) :
    socket (run (row x) t) t ↔ ∀ b, Output (atGate (row x) t b) (b=true) := by
  have l : t<8 := by unfold slot at s;omega
  have p : stamp (run (row x) t) t := by
    rw [h.partial t (by omega),phase s l]
  have a : model (run (row x) t) t=run (row x) t := by
    funext i
    rw [model,h.partial t (by omega)]
    split
    · next m => exact (left _ _ m).symm
    rfl
  rw [socket,and_iff_right s,and_iff_right p,a]
  exact forall_congr' (check h s)

theorem Write.test {b : Bool} (h : Ready x) (w : Write (row x) t b) :
    socket (run (row x) t) t := (LampMiss.test h w.time).mpr w.table

theorem sound (h : Ready x) (p : socket (run (row x) j) t) :
    j%8=t ∧ ∀ b, Output (probe (run (row x) j) t b) (b=true) := by
  have a := h.phase (j/8) (j%8) (by omega)
  rw [show 8*(j/8)+j%8=j by omega] at a
  have q := p.2.1
  rw [a,phase p.1 (by omega)] at q
  refine ⟨q,?_⟩
  obtain ⟨i,k⟩ : ∃ i, j=8*i+t := ⟨j/8,by omega⟩
  rw [k,run_add,h.round] at p ⊢
  exact (test (h.stable _) p.1).mp p

end Rule30.Quick.LampMiss
