import Rule30.QuickLibrarySteerFifthDelay

namespace Rule30.Quick.Seven.Library.Steer.Fifth
open Packet Plan.Packed
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 2048
set_option maxRecDepth 12000

/-! A physical gate riding the first discrepancy to site zero.
The two raw inputs and the eastern tail can be chosen independently. -/

def command (a b : Bool) := 18+4*a.toNat+8*b.toNat

def gate (x : Row) (j : Int) (a b : Bool) :=
  Prefix x j ∧ Has x j 5 (command a b)

def out (a b : Bool) : List (Nat × Nat) :=
  if a || b then [(7,0x79),(8,0xb9)] else [(9,0x39)]

theorem gateCheck : ∀a b : Bool,
    Cone.variableTest 15 (join 1 10 0x339 (command a b)) 5 10 (out a b)=true ∧
      (out a b).all (fun p => valid 4 p.1 p.2)=true := by decide +kernel

variable {x : Row} {a b : Bool} {j : Int}

theorem gate.launch (h : gate x j a b) (e : j%5=4) :
    ∃d : Int,(if a || b then d=1 ∨ d=2 else d=3) ∧ Gap (run x 5) (j+d) := by
  have pre : Has x (j-10) 10 0x339 := by
    apply h.1.read (by omega)
    intro i
    rw [show stock (j-10+i.val)=stock (4+i.val) from space 0 _ _ (by omega)]
    exact (show ∀i : Fin 10,(0x339:Nat).testBit i.val=stock (4+i.val) by decide +kernel) i
  have g : Has x (j-10+↑(10:Nat)) 5 (command a b) := by
    rw [show j-10+↑(10:Nat)=j by omega];exact h.2
  obtain ⟨⟨m,z⟩,l,w⟩ := Cone.variableChoices (pre.append g) (gateCheck a b).1
  have p := List.all_eq_true.mp (gateCheck a b).2 _ l
  simp only [valid,decide_eq_true_eq] at p
  obtain ⟨p,q,_,u⟩ := p
  dsimp only at w
  rw [show min m 10=m by omega,show j-10+↑(5:Nat)=j-5 by omega] at w
  have read (i : Nat) (l : i<m) :
      run x 5 (j-5+i)=if i+1=m then !stock (j-5+i) else stock (j-5+i) := by
    have g := u ⟨i,by omega⟩ l
    dsimp only at g
    rw [←w i l,g,show stock (↑(4:Nat)+i:Int)=stock (j-5+i) from space 0 _ _ (by omega)]
  refine ⟨m-6,?_,?_,?_⟩
  · unfold out at l
    split <;> rename_i q <;> simp [q] at l <;> omega
  · intro i l
    by_cases k : i<j-5
    · rw [h.1.cone 5 i (by omega),cycle]
    have g := read (i-(j-5)).toNat (by omega)
    rw [if_neg (by omega),show j-5+↑(i-(j-5)).toNat=i by omega] at g
    exact g
  have g := read (m-1) (by omega)
  rw [if_pos (by omega),show j-5+↑(m-1:Nat)=j+(m-6:Int) by omega] at g
  rw [g]
  cases stock (j+(m-6:Int)) <;> decide

theorem gate.dates (k : Nat) (h : gate x (5*k+4) a b) :
    trip x (if a || b then 3*k+3 else 3*k+4) := by
  obtain ⟨d,f,p⟩ := h.launch (by omega)
  obtain ⟨n,e,q⟩ := p.arrives (by split at f <;> omega)
  have z : (if a || b then 3*k+3 else 3*k+4)=n+1 := by
    unfold delay at e
    split <;> rename_i g <;> simp [g] at f <;> omega
  rw [z]
  exact trip.prev (h.1 2 (by omega)) q

theorem gate.nor (k : Nat) (h : gate x (5*k+4) a b) :
    run x (15*k+19) 0= !(a || b) := by
  have p : Head x := fun i l => h.1 _ (by omega)
  have g := h.dates k
  split at g
  · rename_i e
    rw [e,show 15*k+19=5*(3*k+3)+4 by omega,run_add,(p.returns g.1).four,g.2];rfl
  rename_i e
  rw [p.beats g.1 _ (by omega),beat,show (15*k+19)%5=4 by omega]
  cases v : a || b <;> simp [v] at e ⊢
  rfl

end Rule30.Quick.Seven.Library.Steer.Fifth
