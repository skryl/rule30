import Rule30.WatchSelect

/-!
For every pass-count program the two operands first compute XOR
into the same initially blank cell. Keeping the second bit fixed, the
entire information distinguishing the two runs is then in that cell.
It controls a later visit to the inputs and the final decision.
-/
namespace Rule30.Watched.Control.Select

open Gates (Op result)

def state (g : Op) (a b : Bool) (t : Nat) := run (input (code g) (load a b)) t

theorem visit (g : Op) (a b : Bool) (i : Nat) (h : i≤count g) :
    state g a b (4*i)=input (hold (count g-i) []) (word (load a b) i) := by
  have p : code g=hold i (hold (count g-i) []) := by
    simp [code,hold,Nat.add_sub_of_le h]
  rw [state,p,(loop _ (active _ _ _)).eq]

theorem loaded (g : Op) (b : Bool) :
    state g true b 0=flip (state g false b 0) 15 := by
  have x : load true b=load false b ^^^ 2^13 := by cases b <;> decide +kernel
  rw [state,state,run,run,x,bit_flip];rfl

theorem blank (g : Op) (a b : Bool) : state g a b 0 35=false := by
  have x : (load a b).testBit 33=false := by cases a <;> cases b <;> decide +kernel
  exact (operand (code g) _ 33).trans x

private theorem five (g : Op) : 5≤count g := by
  exact (show ∀ g : Op, 5≤count g by decide +kernel) g

theorem written (g : Op) (a b : Bool) : state g a b 20 35=(a ^^ b) := by
  have x : (word (load a b) 5).testBit 33=(a ^^ b) := by cases a <;> cases b <;> decide +kernel
  rw [show 20=4*5 by decide,visit _ _ _ _ (five g)]
  exact (operand _ _ 33).trans x

theorem carried (g : Op) (b : Bool) : state g true b 20=flip (state g false b 20) 35 := by
  have x : word (load true b) 5=word (load false b) 5 ^^^ 2^33 := by cases b <;> decide +kernel
  rw [show 20=4*5 by decide,visit _ _ _ _ (five g),visit _ _ _ _ (five g),x,bit_flip];rfl

theorem consumed (g : Op) (a b : Bool) :
    alarm.eventually (state g a b 20) ↔ result g a b=true := by
  rw [←literal]
  have p := loop [] (active a b (count g))
  have z : 20≤4*count g := by have := five g;omega
  constructor
  · rintro ⟨j,e⟩
    exact ⟨20+j,by rw [run_add];exact e⟩
  rintro ⟨j,e⟩
  have le : 20≤j := Nat.le_of_not_lt fun h => p.silent j (by omega) e
  exact ⟨j-20,by rw [state,←run_add,Nat.add_sub_of_le le];exact e⟩

theorem returns (a b : Bool) : state 5 a b 100 15=(!(a ^^ b)) := by
  have x : (word (load a b) 25).testBit 13=(!(a ^^ b)) := by
    cases a <;> cases b <;> decide +kernel
  rw [show 100=4*25 by decide,visit _ _ _ _ (by decide)]
  exact (operand _ _ 13).trans x

theorem activated (b : Bool) : First (state 5 false b 0) (if b then 406 else 350) ∧
    ¬ alarm.eventually (state 5 true b 0) := by
  have h : ∀ a b : Bool, present (load a b) a b := by unfold present;decide +kernel
  cases b
  · exact ⟨evaluate (h false false) 5,evaluate (h true false) 5⟩
  exact ⟨evaluate (h false true) 5,evaluate (h true true) 5⟩

/-- Every even switch after initialization suspends, uniformly
over additional data beyond the first 28 bits. -/
theorem even {w : Nat} {a b : Bool} (h : Match w (load a b) 28) (n : Nat) :
    ¬ alarm.eventually (input (hold (4+2*n) []) w) := by
  have r := h.symm.live 4 (by decide) (active _ _ _)
  have u : Locked (word w 4) := by
    unfold Locked
    rw [(Match.later (n:=12) 4 h).clip]
    cases a <;> cases b <;> decide +kernel
  have c : word w 4%16=2 := by
    rw [((Match.later (n:=12) 4 h).restrict (show 4≤12 by decide)).clip]
    cases a <;> cases b <;> decide +kernel
  have f (j : Nat) : word (word w 4) (2*j)%16=2 := by
    induction j with
    | zero => exact c
    | succ j ih =>
      rw [show 2*(j+1)=2*j+1+1 by omega,u.alternates,u.alternates,ih]
  have d : hold (4+2*n) []=hold 4 (hold (2*n) []) := by simp only [hold,List.append_nil,List.replicate_append_replicate]
  rw [d,(loop _ r).eventual,(loop _ (u.live _)).eventual]
  exact (from_locked (u.forever _) (f n)).silent

end Rule30.Watched.Control.Select
