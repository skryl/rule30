import Rule30.TwoQuickBank

/-!
An effective finite patch. The first instruction chooses a transfer
rate on site 7 at tick 60. The diagnostic comparison changes that
one physical output while keeping the complete unread rail.
-/
namespace Rule30.Two.Quick
open Rule30.Quick.Islands
open Rule30.Quick.Lifetime (background background_mod)

def input (x y : Nat) := List.replicate x true ++ List.replicate y false

def board (x y : Nat) := row (lane (script x y)) (seed false)

def paper (u : List Bool) := script (u.count true) (u.count false)
def raw (u : List Bool) := row (lane (paper u)) (seed false)
def margin (u : List Bool) := width (paper u).length
def encoding : Encoding where
  left := ⟨List.ofFn fun i : Fin 2145 => background i.val,by rw [List.length_ofFn];decide⟩
  right := ⟨[false],by decide⟩
  start u := 1-↑(margin u)
  data u := List.ofFn fun i : Fin (margin u+10) => raw u (1-↑(margin u)+↑i.val)

theorem size (x y : Nat) : (script x y).length=8+13*x+3*(y-1) := by
  have l (i : Nat) : (countdown i).length=i+1 := by
    induction i with
    | zero => rfl
    | succ i ih => rw [countdown,List.length_cons,ih]
  have p (i : Nat) (w : Script) : (plain i w).length=2*i+w.length := by
    induction i with
    | zero => simp [plain]
    | succ i ih => rw [plain,List.length_cons,List.length_cons,ih];omega
  have q (i : Nat) (w : Script) : (loans i w).length=3*i+w.length := by
    induction i with
    | zero => simp [loans]
    | succ i ih => rw [loans,List.length_cons,List.length_cons,List.length_cons,ih];omega
  simp only [script,body,send,ret,stock,List.length_cons,p,q,l]
  omega

theorem ended (w : Script) {j : Nat} (l : w.length≤j) : lane w j=blank := by
  rw [lane,List.getElem?_eq_none l];rfl

theorem west (u : List Bool) (j : Nat) : raw u (-↑(j+margin u))=background j := by
  rw [raw,row,Rule30.Quick.Decade.west]
  exact settled _ 0 (paper u).length (fun _ l => ended _ (by omega)) j

theorem east (u : List Bool) (j : Nat) :
    raw u (1+↑j)=(0x2a8:Nat).testBit j := by
  rw [raw,row,Rule30.Quick.Decade.east,sample];rfl

set_option maxRecDepth 4000 in
theorem patch (u : List Bool) : encoding.row u=raw u := by
  funext i
  rw [Encoding.row]
  by_cases h : i<1-↑(margin u)
  · rw [if_pos (show i<encoding.start u from h)]
    let j := (1-↑(margin u)-i-1).toNat
    have z : encoding.left.read (encoding.start u-i-1).toNat=background j := by
      simp only [encoding,Period.read,List.get_eq_getElem,List.length_ofFn,List.getElem_ofFn]
      exact background_mod j
    rw [z,show i= -↑(j+margin u) by unfold j;omega,west]
  rw [if_neg (show ¬i<encoding.start u from h)]
  have q : (encoding.data u).length=margin u+10 := by simp only [encoding,List.length_ofFn]
  have z : encoding.start u=1-↑(margin u) := rfl
  dsimp only
  split
  · simp only [encoding,List.get_eq_getElem,List.getElem_ofFn]
    rw [show 1-↑(margin u)+(↑(i-(1-↑(margin u))).toNat:Int)=i by omega]
  next l =>
    rw [q,z] at l
    obtain ⟨j,rfl,a⟩ : ∃ j : Nat,i=1+↑j ∧ 10≤j :=
      ⟨(i-1).toNat,by omega,by omega⟩
    rw [east,Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 0x2a8<2^10)
      (Nat.pow_le_pow_right (by decide) a))]
    exact (show ∀ j, (⟨[false],by decide⟩ : Period).read j=false by intro k;simp [Period.read]) _

theorem encoded (x y : Nat) : encoding.row (input x y)=board x y := by
  rw [patch]
  simp [raw,paper,board,input,List.count_replicate]

def mode (y : Nat) (e : Bool) := decide (y=0) ^^ e
def changed (x y : Nat) (e : Bool) := cut (board x y) e
def entry (x y : Nat) (e : Bool) := run (changed x y e) 180

theorem installed (x y : Nat) : Ready (script x y) false (board x y) := placed _ _

theorem gate (x y : Nat) :
    run (board x y) 60 7=decide (y=0) ∧
    (∀ j,changed x y true j≠run (board x y) 60 j ↔ j=7) := by
  have h := installed x y
  rw [script] at h
  exact ⟨h.op.2.1.trans (by simp [toggle]),isolated _⟩

theorem opening (x y : Nat) (e : Bool) :
    Silent (changed x y e) 180 ∧
    Forward (entry x y e) (stock x y) x (mode y e) := by
  have h := installed x y
  rw [script] at h
  obtain ⟨s,g⟩ := h.edit e
  rw [Bool.false_xor] at g
  exact ⟨s,by rw [total];omega,g⟩

theorem ordinary (x y : Nat) : entry x y false=run (board x y) 240 := by
  rw [show 240=60+180 by rfl,run_add]
  rfl

end Rule30.Two.Quick
