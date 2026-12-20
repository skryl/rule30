import Rule30.BobbinLogicTailBoundaryBalanceRun

/-! On these inputs the weighted meter fires at the exact end of
the residue-generating generation, two commands before its translation
through the first high. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Boundary.MeterPort.Balance
open Action (rep)
set_option Elab.async false
set_option maxHeartbeats 2000000

theorem block {x : Machine} {n : Nat} (p : 0<n) (a : Aligned x) (h : Ready x (5*n))
    (j : Nat) (l : j≤9) :
    Aligned (after x j) ∧ At (after x j) (index j) ⟨port j,rep (row j) n⟩ := by
  induction j with
  | zero =>
    unfold Ready at h
    rw [rep.mul] at h
    exact ⟨a,h⟩
  | succ j ih =>
    have u := (ih (by omega)).2
    refine ⟨?_,progress p (by omega) u⟩
    rw [after,u.fires,show index j=⟨j,by omega⟩ by exact Fin.ext (Nat.mod_eq_of_lt (by omega))]
    exact children_ok ⟨j,by omega⟩ n

theorem blockClear {x : Machine} {n : Nat} (p : 0<n) (a : Aligned x) (h : Ready x (5*n))
    (j : Nat) (l : j≤9) : Clear (after x j) := by
  obtain ⟨b,c⟩ := block p a h j l
  have t : ∀i : Fin 10,index i.val=1 → port i.val=4 := by decide
  refine ⟨valid b c,?_⟩
  rw [target,c.pc,c.payload]
  exact fun ⟨k,r⟩ => r (t ⟨j,by omega⟩ k)

theorem cycles {x : Machine} {n : Nat} (p : 0<n) (k : Nat)
    (a : Aligned x) (h : Ready x (5^k*n)) (j : Nat) (l : j≤9*k) :
    Clear (after x j) := by
  induction k generalizing n j with
  | zero =>
    rw [Nat.pow_zero,Nat.one_mul] at h
    rw [show j=0 by omega,after]
    refine ⟨valid a h,fun e => ?_⟩
    have g := e.1
    rw [h.pc] at g
    contradiction
  | succ k ih =>
    rw [Nat.pow_succ,Nat.mul_assoc] at h
    by_cases v : j≤9*k
    · exact ih (by omega) h j v
    have b := (ih (by omega) h (9*k) (by omega)).1.1
    have c := rounds (by omega) k h
    rw [show j=9*k+(j-9*k) by omega,after.add]
    exact blockClear p b c _ (by omega)

theorem ends {x : Machine} {n : Nat} (p : n%5≠0) (h : Ready x n) :
    Valid (after x 1) ∧ target (after x 1) := by
  have h' : At x 0 ⟨4,rep unit n⟩ := h
  rw [after,after,h'.fires]
  constructor
  · refine ⟨variable_ok n,rfl,⟨copies (children unit) n,0,?_,?_⟩⟩
    · exact (checked (w:=children unit) (by decide +kernel)).repeat (by omega)
    · exact congrArg (· ++ lows 0) (batches unit n)
  · rw [target,view]
    simp only [turn,pressure,show delta 0=0 by rfl,Fin.add_zero]
    refine ⟨rfl,?_⟩
    have z : phase n≠0 := fun h => p (congrArg Fin.val h)
    exact (show ∀r : Digit,r≠0 → 4+r≠4 by decide) _ z

theorem first (k m : Nat) (r : m%5≠0) :
    let x := load (5^k*m)
    let t := time x (9*k+2)
    ∀j,j<t → (report (run (enter x) j)=true ↔ j+1=t) := by
  have p : 0<m := by omega
  obtain ⟨h,a⟩ := loaded (5^k*m) (Nat.mul_pos (Nat.pow_pos (by decide)) p)
  have b := ends r (rounds p k h)
  rw [←after.add] at b
  exact fire (n:=9*k+1) (fun j l => cycles p k a h j (by omega)) b.1 b.2

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Boundary.MeterPort.Balance
