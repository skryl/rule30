import Rule30.SuccinctComplexMux

/-! A bank has one output wire for each state. The selectors in a
bank all read the same address digit but have separate data inputs. -/
namespace Rule30.Succinct.Complex.Nor.Mux
set_option maxHeartbeats 2900000
set_option Elab.async false

theorem input (h v : List Bool) (i : Nat) (l : i+v.length≤h.length)
    (a : ∀j, j<v.length → read h (i+j)=read v j) : Reads h i v := by
  induction v generalizing i with
  | nil => trivial
  | cons b v ih =>
    rw [List.length_cons] at l
    refine ⟨by omega,a 0 (by simp),ih _ (by omega) ?_⟩
    intro j e
    rw [show i+1+j=i+(j+1) by omega,a _ (by simp [e])]
    rfl

theorem full (h : List Bool) : Reads h 0 h :=
  input _ _ _ (by omega) (by simp)

theorem cut {h : List Bool} (v w : List Bool) (i : Nat) :
    Reads h i (v++w) ↔ Reads h i v ∧ Reads h (i+v.length) w := by
  induction v generalizing i with
  | nil => simp [Reads]
  | cons b v ih =>
    rw [List.cons_append,Reads,Reads,ih,List.length_cons,
      show i+(v.length+1)=i+1+v.length by omega]
    simp only [and_assoc]

def HoldsAt (h : List Bool) (i : Nat) (b : Bool) := i<h.length ∧ read h i=b

theorem persist (p : Program) {h : List Bool} {i : Nat} {b : Bool}
    (e : HoldsAt h i b) : HoldsAt (visit p h) i b :=
  ⟨by rw [grow];have := e.1;omega,(stable p h i e.1).trans e.2⟩

variable {σ : Type}

def bank (d i : Nat) (w : σ → Wires) : Nat → List σ → Program
  | _, [] => []
  | n, s::ss => tree d i n (w s) ++ bank d i w (n+width d) ss

theorem bankSize (d i n : Nat) (w : σ → Wires) (ss : List σ) :
    (bank d i w n ss).length=ss.length*width d := by
  induction ss generalizing n with
  | nil => simp [bank]
  | cons s ss ih =>
    rw [bank,List.length_append,size,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

variable [DecidableEq σ]

def port (d : Nat) : Nat → List σ → σ → Nat
  | _, [], _ => 0
  | n, x::xs, s => if x=s then endAt n d else port d (n+width d) xs s

theorem fetch (d i : Nat) (w : σ → Wires) (ss : List σ) (s : σ) (c : s∈ss)
    (h v : List Bool) (l : v.length=d) (e : Reads h i v) (b : Bool)
    (u : HoldsAt h (w s v) b) :
    HoldsAt (visit (bank d i w h.length ss) h) (port d h.length ss s) b := by
  subst d
  induction ss generalizing h with
  | nil => contradiction
  | cons t ts ih =>
    rw [bank,append,port]
    by_cases a : t=s
    · subst t
      rw [if_pos rfl]
      apply persist
      refine ⟨?_,(output h v i (w s) e u.1).trans u.2⟩
      rw [grow,size]
      have := pos v.length
      unfold endAt
      omega
    rw [if_neg a]
    let p := tree v.length i h.length (w t)
    have f := ih ((List.mem_cons.mp c).resolve_left (Ne.symm a)) (visit p h)
      (keep p e) (persist p u)
    have g : (visit p h).length=h.length+width v.length := by rw [grow];unfold p;rw [size]
    rw [g] at f
    exact f

end Rule30.Succinct.Complex.Nor.Mux
