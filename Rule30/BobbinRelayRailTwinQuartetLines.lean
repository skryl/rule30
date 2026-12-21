import Rule30.BobbinRelayRailTwinQuartetLine

/-!
A different two-input word may be chosen at each instruction. An
aligned schedule puts all operands directly in the initial tape and
can be followed by an arbitrary terminal field.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Quartet.Line
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 3800

abbrev Script := Nat → Word

structure Uniform (p : Script) (w t : Nat) : Prop where
  span : ∀m,width (p m)=w
  ticks : ∀m,time (p m)=t
  align : ∀m,Aligned (p m)
  phase : t%15=0

def field (p : Script) (u v : Tape) : Nat → Nat → Tape → Tape
  | _,0,s => s
  | k,j+1,s => make (u k) (v k) (p k) (field p u v (k+1) j s)

variable {p : Script} {u v x s : Tape} {w t n k j i r : Nat}

theorem split (p : Script) (u v : Tape) (k j m : Nat) (s : Tape) :
    field p u v k (j+m) s=field p u v k j (field p u v (k+j) m s) := by
  induction j generalizing k with
  | zero => rw [Nat.zero_add,field,Nat.add_zero]
  | succ j ih => rw [Nat.succ_add,field,field,ih,show k+1+j=k+(j+1) by omega]

theorem Uniform.layout (f : Uniform p w t) (u v : Tape) (k j : Nat) :
    Closure.Form (field p u v k j) (w*j) (t*j) := by
  induction j generalizing k with
  | zero => exact Closure.Form.blank
  | succ j ih =>
    have z := (Line.layout (p k) (u k) (v k)).append (ih (k+1))
    rw [f.span,f.ticks,Nat.add_comm w,Nat.add_comm t,←Nat.mul_succ,←Nat.mul_succ] at z
    exact z

theorem Uniform.raw (f : Uniform p w t) (e : r%15=6) (l : k<j) (a : i<w) (u v s : Tape) :
    Closure.prepare r (field p u v 0 j s) (w*k+i)=(pinout (p k) i).read (u k) (v k) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (show k+1≤j by omega)
  rw [Nat.add_assoc, Nat.add_comm 1, split, Nat.zero_add,
    (f.layout u v 0 k).replace r _ (fun _=>false),Rec.concat,if_neg (by omega),
    Nat.add_sub_cancel_left,field]
  have h := f.phase
  exact Line.raw _ (f.align k) (by rw [Nat.add_mod,Nat.mul_mod,h,e,Nat.zero_mul])
    (by rw [f.span];exact a) _ _ _

def Correct (p : Script) (u v : Tape) (state : Nat → Label) (count : Nat → Nat) :=
  ∀m,turn (u m) (v m) (p m) (state m)=state (m+1) ∧
     count m+plus (u m) (v m) (p m) (state m)=count (m+1)

variable {state : Nat → Label} {count : Nat → Nat}

theorem Uniform.execute (f : Uniform p w t) (c : Correct p u v state count)
    (h : AtLabel x n (count k) (state k)) (d : drop x n=field p u v k j s) :
    AtLabel (steps x (t*j)) (n+w*j) (count (k+j)) (state (k+j)) ∧
    drop (steps x (t*j)) (n+w*j)=s := by
  induction j generalizing x n k with
  | zero => exact ⟨h,d⟩
  | succ j ih =>
    rw [field] at d
    have z := run (p k) h d
    rw [f.ticks,f.span,(c k).1,(c k).2] at z
    have q := ih z.1 z.2
    rw [←steps_add,Nat.add_assoc n,Nat.add_comm t,Nat.add_comm w,←Nat.mul_succ,
      ←Nat.mul_succ,show k+1+j=k+(j+1) by omega] at q
    exact q

theorem Uniform.visit (f : Uniform p w t) (c : Correct p u v state count)
    (h : AtLabel x n (count 0) (state 0)) (d : drop x n=field p u v 0 j s) (l : k≤j) :
    AtLabel (steps x (t*k)) (n+w*k) (count k) (state k) ∧
    drop (steps x (t*k)) (n+w*k)=field p u v k (j-k) s := by
  rw [←Nat.add_sub_of_le l,split] at d
  have a := f.execute c h d
  rw [Nat.zero_add] at a
  exact a

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Quartet.Line
