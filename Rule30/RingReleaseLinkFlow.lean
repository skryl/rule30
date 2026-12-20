import Rule30.RingReleaseLinkBand

/-! The station lemma composes for every number of gates, every
choice of operands and every subset of changed intermediate bits. -/
namespace Rule30.RingRelease.Link
open RingScan Carry
set_option Elab.async false
set_option maxHeartbeats 900000

abbrev Code := Nat → Slot
def start (j : Nat) := 22*j
def operand (j : Nat) := start j+13
def port (j : Nat) := start j+21
def put (f : Code) (n : Nat) : Tape := fun i =>
  if i/22<n then tape (record (f (i/22))) (i%22) else false

def mask (n : Nat) (e : Tape) (i : Nat) :=
  if i/22<n ∧ i%22=13 then e (i/22) else false
def toggle (n : Nat) (e x : Tape) : Tape := fun i => x i ^^ mask n e i
def data (f : Code) (e : Tape) (j : Nat) := product (f j).data ^^ e j
def fold (f : Code) (e : Tape) : Nat → Bool
  | 0 => false
  | j+1 => (f j).op.eval (fold f e j) (data f e j)

variable {x : Tape} {j n : Nat} {f : Code}

def Installed (x : Tape) (f : Code) (n : Nat) :=
  ∀ j<n,Block x (start j) (record (f j))

theorem here (f : Code) (n : Nat) : Installed (put f n) f n := by
  intro j h i l
  rw [size] at l
  rw [put,start,Nat.mul_add_div (by decide : 0<22),Nat.div_eq_of_lt l,Nat.add_zero,if_pos h,
    Nat.add_comm _ i,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt l]

theorem atRay (h : j<n) (e : Tape) {i : Nat} (l : i<22) :
    mask n e (start j+i)=(if i=13 then e j else false) := by
  rw [mask,start,Nat.mul_add_div (by decide : 0<22),Nat.div_eq_of_lt l,Nat.add_zero,
    Nat.add_comm _ i,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt l]
  simp [h]

theorem one (h : j<n) (e : Tape) {v : Bool} (r : Block x (start j) (record (f j)))
    (a : pair x (toggle n e (scan x)) (start j)=inbox v) :
    scan x (operand j)=product (f j).data ∧
    scan (toggle n e (scan x)) (operand j)=(data f e j ^^ v) ∧
    pair x (toggle n e (scan x)) (start (j+1))=inbox ((f j).op.eval v (data f e j)) := by
  have b : Same x (toggle n e (scan x)) (start j) 13 := by
    intro i l
    rw [toggle,atRay h _ (by omega),if_neg (by omega),Bool.xor_false]
  have c : Same x (toggle n e (scan x)) (start j+14) 8 := by
    intro i l
    rw [Nat.add_assoc,toggle,atRay h _ (by omega),if_neg (by omega),Bool.xor_false]
  obtain ⟨i,t,k⟩ := station r a b c
  have g : toggle n e (scan x) (start j+13)=data f e j := by
    rw [toggle,i,atRay h _ (by decide),if_pos rfl];rfl
  rw [g] at t k
  exact ⟨i,t,by rw [show start (j+1)=start j+22 by unfold start;omega];exact k⟩

theorem entering (r : Installed x f n) (e : Tape) (l : j≤n) :
    pair x (toggle n e (scan x)) (start j)=inbox (fold f e j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    exact (one (show j<n by omega) e (r j (by omega)) (ih (by omega))).2.2

theorem chain (r : Installed x f n) (e : Tape) (h : j<n) :
    scan x (operand j)=product (f j).data ∧
    scan (toggle n e (scan x)) (operand j)=(data f e j ^^ fold f e j) ∧
    scan (toggle n e (scan x)) (port j)=fold f e (j+1) := by
  have a := one h e (r j h) (entering r e (by omega))
  refine ⟨a.1,a.2.1,?_⟩
  have b : state (toggle n e (scan x)) (start (j+1))=digit (fold f e (j+1)) :=
    congrArg Prod.snd a.2.2
  rw [scan,show port j+1=start (j+1) by unfold port start;omega,b]
  cases fold f e (j+1) <;> rfl

theorem off (n : Nat) (x : Tape) : toggle n dark x=x := by
  funext i
  simp [toggle,mask,dark]

end Rule30.RingRelease.Link
