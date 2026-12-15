import Rule30.OneRead

/-! Unbounded visits to actual tag configurations. Only the finite
residue of the end index is in the control state. -/
namespace Rule30.One
open Rotor.Front.Pair.Compass
open Queue (body)
open ForwardTandem (opening)
open Pulse (Word)
open Plan (Target)
open CTS (Config next)
variable (p : Target)

def label (n : Nat) : p.Phase := ⟨n%p.prog.size,Nat.mod_lt _ p.prog.positive⟩
def source (n : Nat) (w : Word) : Config p.prog := ⟨label p n,w⟩
def emits (n : Nat) (b : Bool) := p.emit (label p n) b
def key (n : Nat) (w : Word) : Code p := ⟨label p n,slot p (size n w)⟩
def entry (n : Nat) (w : Word) := reading (key p n w) (opening n w)
def Valid (n : Nat) (w : Word) := size n w≤(p.width+2)*n+1

theorem rotate (n : Nat) : p.inc (label p n)=label p (n+1) :=
  Fin.ext (Nat.mod_add_mod ..)

theorem pop (n : Nat) (b : Bool) (u : Word) :
    next (source p n (b::u))=source p (n+1) (u++emits p n b) := by
  have e := rotate p n
  unfold Target.inc at e
  cases b <;> simp [next,source,emits,Target.emit,e]

theorem changed (n : Nat) (b : Bool) (u v : Word) :
    (key p n (b::u)).step v=key p (n+1) (u++v) := by
  simp only [Code.step,key,bump_slot,rotate]
  have h : size n (b::u)+v.length=size (n+1) (u++v) := by
    simp only [size,List.length_cons,List.length_append]
    omega
  rw [h]

theorem valid (n : Nat) (b : Bool) (u : Word) (l : Valid p n (b::u)) :
    Valid p (n+1) (u++emits p n b) := by
  have k : (emits p n b).length≤p.width := by
    cases b
    · exact Nat.zero_le _
    · exact p.fits _
  simp only [Valid,size,List.length_cons,List.length_append,Nat.mul_succ] at *
  omega

theorem progress (n : Nat) (b : Bool) (u v : Word) :
    now p n (b::u)<now p (n+1) (u++v) := by
  rw [cost_time]
  apply Nat.lt_add_right
  apply Nat.mul_lt_mul_of_pos_left _ (by have := min_unit p.prog;omega)
  rw [value,value,Nat.pow_succ,Nat.mul_assoc]
  apply Nat.mul_lt_mul_of_pos_left _ (Nat.pow_pos (by decide))
  cases b <;> simp [body,Bool.toNat] <;> omega

theorem zero (n : Nat) (u : Word) :
    Route (now p n (false::u)+1) (entry p n (false::u))
      (now p (n+1) u+1) (entry p (n+1) u) := by
  have h := lowHead (key p n (false::u)) n u
  rw [changed,List.append_nil] at h
  exact h

theorem marked (n : Nat) (w : Word) (h : p.marked (source p n w)) :
    Accept (now p n w+1) (entry p n w) := by
  cases w with
  | nil => simp [source,Target.marked] at h
  | cons b u =>
    cases b with
    | false => simp [source,Target.marked] at h
    | true =>
      have q : (key p n (true::u)).q=p.mark := h.1
      have f := highHead (key p n (true::u)) n u
      rw [onOne,if_pos q] at f
      exact f.forward ⟨0,rfl⟩

theorem step (n : Nat) (b : Bool) (u : Word)
    (l : Valid p n (b::u)) (h : ¬p.marked (source p n (b::u))) :
    Route (now p n (b::u)+1) (entry p n (b::u))
      (now p (n+1) (u++emits p n b)+1) (entry p (n+1) (u++emits p n b)) := by
  cases b with
  | false =>
    rw [show emits p n false=[] from rfl,List.append_nil]
    exact zero p n u
  | true =>
    let a := key p n (true::u)
    have o : a.q≠p.mark := fun q => h ⟨q,rfl⟩
    have d : emits p n true=a.prod := rfl
    have r : a.r=slot p (size (n+1) u) := by
      have e : size n (true::u)=size (n+1) u := by
        simp only [size,List.length_cons];omega
      exact congrArg (slot p) e
    have f := highHead a n u
    rw [onOne,if_neg o] at f
    rw [d]
    by_cases y : a.prod=[]
    · rw [if_pos y] at f
      rw [y,List.append_nil]
      have g : a.step []=key p (n+1) u := by
        simpa using changed p n true u []
      rw [g] at f
      exact f
    rw [if_neg y] at f
    have m : 0<body a.prod := by
      cases e : a.prod with
      | nil => exact False.elim (y e)
      | cons x xs => rw [body];omega
    have v : size (n+1) u≤(p.width+2)*(n+1) := by
      simp only [Valid,size,List.length_cons,Nat.mul_succ] at *
      omega
    have k := write a (n+1) u m r v
    have g : a.step a.prod=key p (n+1) (u++a.prod) := changed p n true u _
    rw [g] at k
    exact f.trans k

end Rule30.One
