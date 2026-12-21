import Rule30.ComplexityShieldMachine

/-! Find the designated cell of every instruction. A guard can enlarge
the distance to the next operand, but never changes the polarity or
combines the operands. -/
namespace Rule30.Complexity.Sweep.Drift.Isolated
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000
set_option Elab.async false

variable {α : Type} {n : Nat}
open RingScan
open ForwardLoom.Bobbin.Relay Shadow.Control
open Rail.Profile.Fifteen.Branch.Pick.Short.Twin Stage
open Rail.Profile.TwentyThree.ArrayBit.Parallel Field Pair.Trio.Logic Store
variable {x s : Tape} {j i : Nat}
variable (g : Sensor) (r : Schedule α n) (d : Nat) (v : α → Bool)

private theorem move (u : α → Bool) (p : Flow.Program α) (s : Tape) (k : Nat) :
    reserve k (Flow.string u p s)=Flow.string u p (reserve k s) := by
  induction p with
  | nil => rfl
  | cons a p ih => rw [Flow.string,Flow.string,Flow.Op.moveReserve,ih]

private theorem widen (u : α → Bool) (p : Flow.Program α) :
    Prefix (Flow.string u p) (5308*p.length) := by
  induction p with
  | nil => exact fixed (fun _ => false) 0
  | cons a p ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm]
    exact (a.op.size _).thenDo ih

theorem back (k m : Nat) (s : Tape) :
    reserve k (Flow.back m s)=reserve (k+303*m) s := by
  induction m generalizing k with
  | zero => rw [Flow.back,Nat.mul_zero,Nat.add_zero]
  | succ m ih =>
    have q (a : Tape) : reserve k (reserve 303 a)=reserve (303+k) a := by
      rw [reserve,reserve,Flow.Aligned.consecutive,stack,stack,←append_train]
      rfl
    rw [Flow.back,q,ih,show 303+k+303*m=k+303*(m+1) by omega]

def port : Nat → List (Slot α n) → Nat → Nat → Option (Option α)
  | _,[],_,_ => none
  | t,a::p,k,z =>
    match Flow.keyAt (r.issue t a) (k+plate g r d t) z with
    | some key => some key
    | none => port (t+1) p (k+plate g r d t+5308*r.length) z

theorem every (frame : Shield.Frame g.pack g.width (12*d))
    (v' : α → Bool) (p : List (Slot α n)) (t : Nat)
    (s : Tape) (z : Nat) {w : Tape → Tape} (h : Prefix w j) :
    steps (w (reserve (age r d t) (plan g r d v t p s))) 2 z=
      match port g r d t p j z with
      | some key => input v key
      | none => steps (w (reserve (age r d t) (plan g r d v' t p s))) 2 z := by
  induction p generalizing t w j with
  | nil => simp only [plan,port]
  | cons a p ih =>
    obtain ⟨u,f,y⟩ := frame.install (age r d t)
    have peel (v : α → Bool) :
        reserve (age r d t) (plan g r d v t (a::p) s) =
          u (Flow.string (input v) (r.issue t a)
            (reserve (age r d (t+1)) (plan g r d v (t+1) p s))) := by
      rw [plan,y,Flow.flattenLoad,move,back,r.size,age]
    rw [peel,peel,port]
    have q : Prefix (fun s=>w (u s)) (j+plate g r d t) := h.thenDo f
    have m := Flow.bits (input v) (input v') (r.issue t a)
      (reserve (age r d (t+1)) (plan g r d v (t+1) p s)) q z
    cases k : Flow.keyAt (r.issue t a) (j+plate g r d t) z with
    | some key =>
      rw [k] at m
      exact m
    | none =>
      rw [k] at m
      have e := q.thenDo (widen (input v') (r.issue t a))
      rw [r.size] at e
      exact m.trans (ih (t+1) e)

theorem unsigned (frame : Shield.Frame g.pack g.width (12*d))
    (p : List (Slot α n)) (z : Int) :
    (∃c : Bool,∀v : α → Bool,window g r d v p z=c) ∨
      (∃k : α,∀v : α → Bool,window g r d v p z=v k) := by
  by_cases e : site g r d p-↑(time r d p)≤z ∧ z≤site g r d p+↑(time r d p)
  · by_cases y : 0<z
    · exact .inl ⟨false,fun v=> by rw [window,if_pos e];exact RingScan.blank _ _ y⟩
    let zero : α → Bool := fun _=>false
    have l (v : α → Bool) : window g r d v p z=
        match port g r d 0 p 16 (-z).toNat with
        | some key => input v key
        | none => steps (board g r d zero p) 2 (-z).toNat := by
      rw [window,if_pos e,seed,RingScan.row,if_neg y]
      exact every g r d v frame zero p 0 (prefixTape [false] Field.empty)
        (-z).toNat (w:=Machine.Fixed.supply 0 false) (fixed (Field.head false).testBit 16)
    cases c : port g r d 0 p 16 (-z).toNat with
    | none => exact .inl ⟨_,fun v => by rw [l,c]⟩
    | some k =>
      cases k with
      | none => exact .inl ⟨false,fun v=>by rw [l,c];rfl⟩
      | some a => exact .inr ⟨a,fun v=> by rw [l,c];rfl⟩
  exact .inl ⟨false,fun v=>if_neg e⟩

end Rule30.Complexity.Sweep.Drift.Isolated
