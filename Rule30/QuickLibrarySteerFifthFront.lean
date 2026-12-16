import Rule30.QuickLibrarySteerFifthAlarm

namespace Rule30.Quick.Seven.Library.Steer.Fifth
open Packet Plan.Packed
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 2048
set_option maxRecDepth 12000

/-! Track the first discrepancy from the clock, allowing an
arbitrary infinite eastern continuation. Five ordinary ticks give
the complete transition relation below. -/

structure Gap (x : Row) (j : Int) : Prop where
  left : Prefix x j
  here : x j≠stock j

def starts : Nat → Nat
  | 0 => 0x79c
  | 1 => 0x5ce
  | 2 => 0xe7
  | 3 => 0x273
  | _ => 0x339

def ends : Nat → List (Nat × Nat)
  | 0 => [(4,0x4)]
  | 1 => [(3,0x2)]
  | 2 => [(5,0x17),(4,0xf)]
  | 3 => [(5,0x3)]
  | _ => [(4,0x1),(8,0xb9),(7,0x79),(9,0x39),(10,0x139)]

def turn (r d : Int) :=
  (r=0 ∧ d= -2) ∨ (r=1 ∧ d= -3) ∨ (r=2 ∧ (d= -1 ∨ d= -2)) ∨
  (r=3 ∧ d= -1) ∨ (r=4 ∧ (d= -2 ∨ 1≤d ∧ d≤4))

instance (r d : Int) : Decidable (turn r d) := by unfold turn;infer_instance

def valid (r m z : Nat) :=
  decide (0<m ∧ m≤10 ∧ turn r (m-6:Int) ∧
    ∀i : Fin 10,i.val<m → z.testBit i.val=
      if i.val+1=m then !stock (r+i.val:Int) else stock (r+i.val:Int))

theorem checked : ∀r : Fin 5,
    (∀i : Fin 11,(starts r.val).testBit i.val=
      if i.val=10 then !stock (r.val+i.val:Int) else stock (r.val+i.val:Int)) ∧
    Cone.variableTest 11 (starts r.val) 5 10 (ends r.val)=true ∧
    (ends r.val).all (fun p => valid r.val p.1 p.2)=true := by decide +kernel

variable {x : Row} {j : Int}

theorem Gap.advance (h : Gap x j) :
    ∃d : Int,turn (j%5) d ∧ Gap (run x 5) (j+d) := by
  let r : Fin 5 := ⟨(j%5).toNat,by omega⟩
  have e : (r.val:Int)=j%5 := by unfold r;dsimp;omega
  obtain ⟨a,b,c⟩ := checked r
  have f : Has x (j-10) 11 (starts r.val) := by
    intro i l
    have v := a ⟨i,l⟩
    dsimp only at v
    rw [v,show stock (r.val+i:Int)=stock (j-10+i) from space 0 _ _ (by omega)]
    split
    · rename_i u;subst i
      rw [show j-10+↑(10:Nat)=j by omega]
      have p := h.here
      cases q : x j <;> cases s : stock j <;> simp [q,s] at p ⊢
    exact (h.left _ (by omega)).symm
  obtain ⟨⟨m,z⟩,l,w⟩ := Cone.variableChoices f b
  have p := List.all_eq_true.mp c _ l
  simp only [valid,decide_eq_true_eq] at p
  obtain ⟨p,q,v,u⟩ := p
  dsimp only at w
  rw [show min m 10=m by omega,show j-10+↑(5:Nat)=j-5 by omega] at w
  have read (i : Nat) (l : i<m) :
      run x 5 (j-5+i)=if i+1=m then !stock (j-5+i) else stock (j-5+i) := by
    have g := u ⟨i,by omega⟩ l
    dsimp only at g
    rw [←w i l,g,show stock (r.val+i:Int)=stock (j-5+i) from space 0 _ _ (by omega)]
  rw [e] at v
  refine ⟨m-6,v,?_,?_⟩
  · intro i l
    by_cases k : i<j-5
    · rw [h.left.cone 5 i (by omega),cycle]
    have g := read (i-(j-5)).toNat (by omega)
    rw [if_neg (by omega),show j-5+↑(i-(j-5)).toNat=i by omega] at g
    exact g
  have g := read (m-1) (by omega)
  rw [if_pos (by omega),show j-5+↑(m-1:Nat)=j+(m-6:Int) by omega] at g
  rw [g]
  cases stock (j+(m-6:Int)) <;> decide

end Rule30.Quick.Seven.Library.Steer.Fifth
