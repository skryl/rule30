import Rule30.ForwardLoomRegisterRow

/-! Two finite patches separated by one initial cell. They see the
same five samples in round four. Earlier updates cause a different
decision. One of them sees those same samples again at round seven. -/
namespace Rule30.ForwardLoom.Register
open Rotor.Front.Pair.Compass.Queue.Flare
open Valve (aligned At probe)

def seed (b : Bool) := if b then 0x3a78 else 0x13a78

def idx (b : Bool) := if b then 4 else 7

def input (d : Nat) (b : Bool) := row 0 d (seed b)

def source (d : Nat) := code 0 d 17 (fun w => seed (w.headD false))

def data (b : Bool) : Nat → Nat × Nat :=
  if b then fun j => [(3,13),(2,11),(1,12),(2,17),(0,29)].getD j (0,0)
  else fun j => [(3,1),(2,10),(1,14),(1,12),(2,29),(3,7),(2,17),(0,29)].getD j (0,0)

def trace (x : Row) (j : Nat) :=
  (state (run x (11*j)) 1,sample (run x (11*j)) 1)

variable {b : Bool} {d j : Nat}

theorem placed (h : aligned 1 d) (b : Bool) :
    (source d).row [b]=input d b :=
  encode h (by cases b <;> decide)

theorem live (h : aligned 1 d) (b : Bool) : Merged (input d b) 0 d :=
  initial h (by cases b <;> decide)

theorem one (d : Nat) : input d false=Copy.flip (input d true) 38 := by
  funext i
  by_cases a : i<site 1
  · have e : i≠38 := by dsimp [site] at a;omega
    simp only [input,row,Copy.flip,if_neg e,Valve.join,Rounds.install,if_pos a]
  have c : ¬i≤Valve.ray d := by dsimp [site,Valve.ray] at *;omega
  obtain ⟨k,rfl⟩ : ∃ k : Nat,i=site 1+↑k := ⟨(i-site 1).toNat,by omega⟩
  rw [input,input,row,row,Copy.flip,Valve.join,Valve.join,if_neg c,if_neg c,
    Rounds.initial 1 _ k,Rounds.initial 1 _ k,show seed false=seed true ^^^ 2^16 by decide,
    Nat.testBit_xor,Nat.testBit_two_pow]
  split
  · rw [decide_eq_true (by dsimp [site] at *;omega),Bool.xor_true]
  rw [decide_eq_false (by dsimp [site] at *;omega),Bool.xor_false]

private theorem test : ∀ b : Bool, ∀ j : Fin 8, j.val≤idx b →
    Rounds.waits (fun y => (y/2048%4,packed y)==data b j.val) j.val (seed b)=true :=
  by decide +kernel

theorem table (b : Bool) (u : j≤idx b) (v : 11*j≤d) :
    trace (input d b) j=data b j := by
  have z := test b ⟨j,by cases b <;> dsimp [idx] at u <;> omega⟩ u
  obtain ⟨y,e,p,w,_⟩ := Rounds.through
    (Rounds.armed 1 (y:=seed b) (by cases b <;> decide))
    (Rounds.initial _ _) z
  dsimp only at e
  rw [beq_iff_eq] at e
  rw [trace,input,row,memory _ 0 v,sampleAt _ 0 v,←e]
  apply Prod.ext
  · dsimp only [state]
    rw [Rounds.packed w]
    omega
  dsimp only [sample,packed]
  congr 1
  · exact w 13
  all_goals exact Rounds.path p w (by decide) 13

theorem fires (b : Bool) (u : 11*idx b≤d) :
    First (input d b) 1 (idx b) := by
  have equiv (k : Nat) (v : k≤idx b) :
      accepted (input d b) 1 k ↔ send (data b k).1 (data b k).2 := by
    rw [←table b v (d:=d) (by omega)]
    rfl
  constructor
  · rw [equiv _ (by omega)]
    cases b <;> decide
  intro i hi
  rw [equiv _ (by omega)]
  have excluded : ∀ b : Bool, ∀ i : Fin 8, i.val<idx b →
      ¬send (data b i.val).1 (data b i.val).2 := by decide +kernel
  exact excluded b ⟨i,by cases b <;> dsimp [idx] at hi <;> omega⟩ hi

theorem history (d : Nat) (b : 77≤d) :
    trace (input d true) 0=(3,13) ∧ trace (input d false) 0=(3,1) ∧
    trace (input d true) 4=(0,29) ∧ trace (input d false) 4=(2,29) ∧
    trace (input d false) 5=(3,7) ∧ trace (input d false) 7=(0,29) ∧
    First (input d true) 1 4 ∧ First (input d false) 1 7 := by
  refine ⟨table true (by decide) (by omega),table false (by decide) (by omega),
    table true (by decide) (by omega),table false (by decide) (by omega),
    table false (by decide) (by omega),table false (by decide) (by omega),
    fires true ?_,fires false ?_⟩ <;> dsimp [idx] <;> omega

theorem route (h : aligned 1 d) (u : 77≤d) (b : Bool) :
    probe.eventually (input d b) ↔ 11*idx b+40<d := by
  have m := live h b
  have t := fires b (d:=d) (by cases b <;> dsimp [idx] <;> omega)
  constructor
  · intro g
    obtain ⟨k,r,e⟩ := m.heard.mp g
    have a := Nat.le_of_not_lt (fun a => t.2 k a r)
    dsimp [flightTime] at e
    omega
  intro a
  exact m.heard.mpr ⟨_,t.1,a⟩

theorem difference :
    At (input 95 true) 84 ∧ ¬probe.eventually (input 95 false) ∧
    At (input 128 false) 117 := by
  refine ⟨((live (d:=95) (by unfold aligned;decide) true).time _).mpr ⟨4,fires true (by decide),
    by decide,by decide⟩,?_,((live (d:=128) (by unfold aligned;decide) false).time _).mpr
      ⟨7,fires false (by decide),by decide,by decide⟩⟩
  rw [route (by unfold aligned;decide) (by decide)]
  decide

end Rule30.ForwardLoom.Register
