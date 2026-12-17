import Rule30.Quad.CommandRelayAlarm

/-!
A finite prefix of stationary gates, one designated decision, then
a repeating NAND controller. The detector is tested on every tick.
All later cells of the register remain in the ordinary evolution.
-/
namespace Rule30.Quad.Command.BobbinStation
open Motion (Tape)
open Stream (wire)
open FiniteDriver (Machine)
set_option Elab.async false
set_option maxHeartbeats 1200000

def tail : Program := ⟨.nand,[]⟩
def supply (s : List Op) := wire s (controller .erase tail.wire)
def load (s : List Op) (a : Nat) : Row := fun i =>
  if i≤0 then supply s (-i).toNat else (payload true a).testBit (i-1).toNat

/-- Close a finite transducer so that its feedback supplies its own inputs. -/
private def clock (m : Machine) : Machine where
  state := m.state
  out := fun a _ => m.out a false
  next := fun a _ => m.next a (m.out a false)

private theorem constant (m : Machine) (v : Tape) : (clock m).run v=m.source := by
  have e (n : Nat) : (clock m).history v n=m.feedback n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Machine.history,ih];rfl
  funext i
  rw [Machine.run,e]
  rfl

/-- For every prefix one ultimately periodic western tape serves all inputs. -/
theorem periodic (s : List Op) :
    ∃ a d : Nat, 0<d ∧ ∀ i≥a, supply s (i+d)=supply s i := by
  let f := circuit (s++[.erase])
  let m := f.comp (clock (circuit tail.ops))
  have e : m.source=supply s := by
    have d : m.delayed := by exact fun _ _ => rfl
    rw [←m.fixed d,show m=f.comp (clock (circuit tail.ops)) from rfl,
      Machine.combine,constant]
    change (circuit (s++[.erase])).run tail.wire=_
    rw [Stream.connected,Stream.linked,Stream.wire,Stream.wire,supply]
  obtain ⟨a,d,p,_,h⟩ := m.periodic
  rw [e] at h
  exact ⟨a,d,p,h⟩

theorem entry (s : List Op) (a : Nat) :
    Input (load s a) (supply s) true ∧ Compact.Suffix (load s a) 1 (payload true a) := by
  have e (j : Int) (h : 0<j) : load s a j=seed tail true a j := by
    rw [load,seed,if_neg (by omega),if_neg (by omega)]
  constructor
  · apply make
    · intro i
      rw [load,if_pos (by omega),show (-(0-↑i:Int)).toNat=i by omega]
    · rw [e _ (by decide)]
      exact (prepared tail true a).data
    intro j l u
    rw [e _ (by omega)]
    rw [show j=1+↑(j-1).toNat by omega,
      (prepared tail true a).digits (by omega),if_neg (by omega)]
  intro i
  rw [e _ (by omega)]
  exact suffix tail true a i

theorem fixed (i : Nat) : current tail i=tail := by
  induction i with
  | zero => rfl
  | succ i ih => rw [current,ih];rfl

variable {x y : Row} {p r : Bool} {s : List Op} {op q : Op} {v w : Tape}

private theorem gap (h : Input x (controller op (controller q v)) p)
    {t : Nat} (lo : 0<t) (hi : t<272) : ¬ Pair.detector.fires (run x t) := by
  intro g
  have a := guarantees (op:=Op.erase) (p:=false) g
  rw [←run_add] at a
  by_cases b : t+8<272
  · have := (h.phase _ b).mp a
    omega
  have c := h.round.phase (t+8-272) (by omega)
  rw [←run_add,show 272+(t+8-272)=t+8 by omega] at c
  have := c.mp a
  omega

theorem alarm (h : Input x (supply s) p) (ok : Op.erase∉s) (t : Nat) :
    Pair.detector.fires (run x t) ↔ t=s.length*272 ∧ run x (s.length*272) 6=true := by
  induction s generalizing x p t with
  | nil =>
    change Input x (controller .erase tail.wire) p at h
    by_cases z : t=0
    · subst t
      simp only [List.length_nil,Nat.zero_mul,run,Pair.detector,h.watch,h.data];simp
    refine iff_of_false ?_ (by simp [z])
    by_cases b : t<272
    · have y := h
      rw [tail.begin] at y
      exact gap y (by omega) b
    rw [show t=272+(t-272) by omega,run_add,Pair.detector,timed h.round]
    rintro ⟨n,_,e,_⟩
    rw [fixed] at e
    exact (show Op.nand≠Op.erase by decide) e
  | cons o s ih =>
    change Input x (controller o (supply s)) p at h
    have e : o≠Op.erase := by intro z;subst o;exact ok (by simp)
    have f : Op.erase∉s := fun a => ok (List.mem_cons_of_mem o a)
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm _ 272]
    by_cases b : t<272
    · refine iff_of_false ?_ (by omega)
      by_cases z : t=0
      · subst t
        change ¬ (watch .erase false).fires x
        rw [h.watch];simp [e]
      cases s with
      | nil => exact gap (q:=.erase) (v:=tail.wire) h (by omega) b
      | cons q s => exact gap (q:=q) (v:=supply s) h (by omega) b
    rw [show t=272+(t-272) by omega,run_add,run_add,ih h.round f]
    exact and_congr (by omega) Iff.rfl

/-- The post-decision circuit keeps making data-dependent choices.
At least one gate in every two is sensitive to site seven. -/
theorem later (h : Input x (supply s) p) (k : Nat) :
    let z := run x (s.length*272+272)
    result z k=(!(prior z k && data z k)) ∧
    prior z (k+1)=result z k ∧ (prior z k=true ∨ prior z (k+1)=true) := by
  obtain ⟨b,g⟩ := Stream.passage h
  dsimp only
  rw [run_add]
  have a := computer g.round k
  rw [fixed] at a
  exact ⟨a.1,a.2,repeated g.round k (Or.inl (by rw [fixed];rfl))⟩

end Rule30.Quad.Command.BobbinStation
