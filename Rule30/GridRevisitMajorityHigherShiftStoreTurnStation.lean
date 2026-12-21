import Rule30.GridRevisitMajorityHigherShiftStoreTurnBeacon

/-!
A fixed site receives the six Boolean values at arbitrarily late
appointments. The family has exactly the same background on both
sides, including the phase of its western period.
-/
namespace Rule30.Grid.Revisit.Majority.Higher.Shift.Store.Turn.Station
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
set_option Elab.async false

def position (k : Nat) := (20:Int)+9*k
def row (k : Nat) (a b c : Bool) := setup (position k) a b c supply
def tick (k : Nat) := 21+13*k
def count (k : Nat) (a b c : Bool) := number a (signed a b c)+k

def Reception (x : Row) (t u : Nat) :=
  (∀i<11,run x (t+i) 0=signal (u.testBit 0) (u.testBit 1) i) ∧
    ∀m : Nat,(run (toggle (run x (t+7)) 0) (6+13*m) (-4-9*m) ^^
      run x (t+13+13*m) (-4-9*m))=(!u.testBit 0)

theorem receives (k : Nat) (a b c : Bool) :
    Reception (row k a b c) (tick k) (count k a b c) := by
  have h := forever (seed (position k) a b c supply)
  have f : position k-21-9*k+1=0 := by unfold position;omega
  constructor
  · intro i e
    have g := h.watch k i e
    rw [f,←run_add,←Nat.add_assoc] at g
    exact g
  intro m
  have d := h.control k m
  rw [f,show position k-21-9*k-3-9*m= -4-9*m by unfold position;omega,
    ←run_add _ 21 _,←run_add _ 21 _,←Nat.add_assoc,←Nat.add_assoc,←Nat.add_assoc] at d
  exact d

variable {s q : Nat}

theorem shift (g : ∀a b c i,i≤(20:Int)-65-↑s →
    setup 20 a b c supply (i-↑q)=setup 20 a b c supply i)
    (m : Nat) (a b c : Bool) (i : Int) (e : i≤ -45-↑s) :
    row (q*m) a b c i=row 0 false false false i := by
  have h (d : Nat) :
      setup 20 false false false supply (i-↑(q*d:Nat))=setup 20 false false false supply i := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Nat.mul_succ,Int.natCast_add,←Int.sub_sub,g _ _ _ _ (by omega),ih]
  have z : row (q*m) a b c i=setup 20 false false false supply (i-↑(q*(9*m):Nat)) := by
    rw [row,only _ false false _ a b,install,if_neg (by unfold position;omega)]
    rw [setup,setup,Fan.entry,Fan.entry,if_pos (by unfold position;omega),if_pos (by omega)]
    rw [show q*(9*m)=9*(q*m) by rw [←Nat.mul_assoc,Nat.mul_comm q, Nat.mul_assoc],
      show 1-position (q*m)+i=1-20+(i-↑(9*(q*m):Nat)) by unfold position;omega]
  exact z.trans (h _)

theorem appointments :
    ∃s q : Nat,0<q ∧ s+q≤2^68 ∧
      (∀i : Int,i≤ -45-↑s → row 0 false false false (i-↑q)=row 0 false false false i) ∧
      ∀m : Nat,∀a b c : Bool,
        let x := row (q*m) a b c
        (∀i : Int,i≤ -45-↑s → x i=row 0 false false false i) ∧
        (∀i : Int,position (q*m)+1<i → x i=false) ∧
        Reception x (tick (q*m)) (count (q*m) a b c) := by
  obtain ⟨s,q,l,d,g,_⟩ := common 20
  refine ⟨s,q,l,d,?_,?_⟩
  · intro i e;exact g false false false i (by omega)
  intro m a b c
  refine ⟨shift g m a b c,?_,receives ..⟩
  intro i h;rw [row,setup,Fan.entry,if_neg (by omega),if_neg (by omega)]

end Rule30.Grid.Revisit.Majority.Higher.Shift.Store.Turn.Station
