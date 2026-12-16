import Rule30.TagRelayApexLoss
import Rule30.TagRelayApexSirenPacket

/-! A physical drop is a one-cell fault on the already generated
0110. Neither the initial tape nor any future command depends on
which transmissions are hit. -/
namespace Rule30.TagRelay.Apex.Siren.Drop
open HiddenTile.Holly.Home.Sixteen (Nibble)
open Rule30.Packet (Has)

abbrev Faults := Nat → Bool

def atTick (e : Faults) (t : Nat) :=
  if t%visit=2066 then e (t/visit) else false

def clear (b : Bool) (z : Row) : Row :=
  if b then fun j => if j= -876 then false else z j else z

/-- First take an ordinary Rule 30 step. A fault, if any, occurs
after that step, before measuring the resulting row. -/
def trial (x : Row) (e : Faults) : Nat → Row
  | 0 => x
  | t+1 => clear (atTick e (t+1)) (Rule30.step (trial x e t))

def clean : Faults := fun _ => false
def origin (x : Row) (e : Faults) (n : Nat) := trial x e (visit*n)
def generated (x : Row) (e : Faults) (n : Nat) :=
  Rule30.step (trial x e (visit*n+2065))

variable {x : Row} {i : Nibble} {e : Faults} {n t : Nat}

theorem unedited (x : Row) (t : Nat) : trial x clean t=run x t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [trial,ih,atTick,clean,clear,run]

theorem off (e : Faults) (n : Nat) (h : t≤visit) (p : t≠2066) :
    atTick e (visit*n+t)=false := by
  rw [atTick,Nat.mul_add_mod,if_neg]
  unfold visit at *;omega

theorem before (x : Row) (e : Faults) (n : Nat) (l : t<2066) :
    trial x e (visit*n+t)=run (origin x e n) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [←Nat.add_assoc,trial,show visit*n+t+1=visit*n+(t+1) by omega,
      off e n (by unfold visit;omega) (by omega),ih (by omega)]
    rfl

theorem produced (x : Row) (e : Faults) (n : Nat) :
    generated x e n=run (origin x e n) 2066 := by
  rw [generated,before x e n (by decide)]
  rfl

theorem cleared (x : Row) (e : Faults) (n : Nat) :
    trial x e (visit*n+2066)=clear (e n) (generated x e n) := by
  rw [show visit*n+2066=visit*n+2065+1 by omega,trial]
  have p : atTick e (visit*n+2065+1)=e n := by
    rw [show visit*n+2065+1=visit*n+2066 by omega,atTick,Nat.mul_add_mod,
      if_pos (by decide)]
    congr 1
    unfold visit;omega
  rw [p]
  rfl

theorem after (x : Row) (e : Faults) (n : Nat) (l : t≤15314) :
    trial x e (visit*n+(2066+t))=
      run (clear (e n) (run (origin x e n) 2066)) t := by
  induction t with
  | zero => rw [Nat.add_zero,run,cleared,produced]
  | succ t ih =>
    rw [show visit*n+(2066+t.succ)=visit*n+(2066+t)+1 by omega,trial,
      show visit*n+(2066+t)+1=visit*n+(2066+t.succ) by omega,
      off e n (by unfold visit;omega) (by omega),ih (by omega)]
    rfl

private theorem unaffected {z : Row} (h : Prepared z i) (p : i≠5) (b : Bool) :
    clear b (run z 2066)=run z 2066 := by
  have u := packet (f:=step) (k:=spins) (launch h) 1 (by decide)
  rw [if_neg p] at u
  have a : run z 2066 (-876)=false := u.symm
  cases b with
  | false => rfl
  | true =>
    funext j
    by_cases k : j= -876
    · subst j;exact a.symm
    simp [clear,k]

/-- The full controller state at every subsequent boundary agrees
with the undisturbed orbit. This includes the entire western tape. -/
theorem boundary (g : Prepared x i) (e : Faults) (n : Nat) :
    Prepared (origin x e n) (position i n) := by
  induction n with
  | zero => exact g
  | succ n ih =>
    have a : origin x e (n+1)=
        run (clear (e n) (run (origin x e n) 2066)) 15314 := by
      rw [origin,Nat.mul_succ,show visit*n+visit=visit*n+(2066+15314) by unfold visit;omega]
      exact after x e n (Nat.le_refl _)
    rw [a,next]
    by_cases p : position i n=5
    · rw [p] at ih ⊢
      cases h : e n with
      | false =>
        rw [show clear false=fun z => z by rfl,←run_add]
        exact step.returned (k:=spins) (y:=Stream.tape program 0) (launch ih)
      | true =>
        exact Loss.returned step (k:=spins) (y:=Stream.tape program 0) (launch ih)
    rw [unaffected ih p,←run_add]
    exact step.returned (k:=spins) (y:=Stream.tape program 0) (launch ih)

/-- A packet is physically present immediately before a possible loss.
Exactly one of its two high cells is cleared. -/
theorem emission (g : Prepared x i) (e : Faults) (n : Nat) :
    Has (generated x e n) (-877) 4 (if position i n=5 then 6 else 0) := by
  rw [produced]
  exact packet (f:=step) (k:=spins) (launch (boundary g e n))

theorem single (g : Prepared x i) (e : Faults) (n : Nat) (j : Int) :
    trial x e (visit*n+2066) j≠generated x e n j ↔
      j= -876 ∧ e n=true ∧ position i n=5 := by
  rw [cleared]
  have a := (emission g e n 1 (by decide)).symm
  rw [show (-877:Int)+↑(1:Nat)= -876 by decide] at a
  by_cases p : j= -876
  · subst j
    cases h : e n <;> by_cases r : position i n=5 <;> simp [clear,a,r] <;> decide
  cases h : e n <;> simp [clear,p]

theorem received (g : Prepared x i) (e : Faults) (n : Nat) :
    Has (trial x e (visit*n+2066)) (-877) 4
      (if position i n=5 then (if e n then 4 else 6) else 0) := by
  rw [cleared]
  intro j l
  have a := (emission g e n j l).symm
  have u (b : Bool) (z : Row) (r : Int) :
      clear b z r=(if b=true ∧ r= -876 then false else z r) := by
    cases b <;> simp [clear]
  rw [u,a]
  rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega) with rfl|rfl|rfl|rfl <;>
    cases h : e n <;> by_cases p : position i n=5 <;> simp [p] <;> decide

def profile (i : Nibble) (b : Bool) (t : Nat) :=
  if i=5 ∧ b=true then Loss.missed t else Fixed.tone i t

theorem column (g : Prepared x i) (e : Faults) (n : Nat) (l : t≤14284) :
    trial x e (visit*n+t) sensor=profile (position i n) (e n) t := by
  have a := boundary g e n
  have u : trial x e (visit*n+t)=
      if e n then Loss.trial (origin x e n) t else run (origin x e n) t := by
    by_cases b : t<2066
    · rw [before x e n b,Loss.trial,if_pos b,ite_self]
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt b)
    rw [after x e n (by omega),Loss.trial,if_neg b,Nat.add_sub_cancel_left]
    cases h : e n
    · rw [if_neg (by decide),run_add]
      rfl
    rfl
  have h := launch a
  have p : t≤2161+9*distance spins := by change t≤14284;exact l
  have q := Beacon.hears (r:=reader) (y:=step.west (carry spins (Stream.tape program 0)))
    h (far spins) p
  rw [u,profile]
  cases r : e n
  · simp [q]
  rw [if_pos rfl]
  by_cases z : position i n=5
  · rw [if_pos ⟨z,rfl⟩]
    rw [z] at h
    exact Loss.sample (y:=step.west (carry spins (Stream.tape program 0))) h (far spins) p
  rw [if_neg (by simp [z]),←q,Loss.trial]
  split
  · rfl
  have eq : Loss.erase (origin x e n)=run (origin x e n) 2066 := unaffected a z true
  rw [eq,←run_add,show 2066+(t-2066)=t by omega]

end Rule30.TagRelay.Apex.Siren.Drop
