import Rule30.BobbinLogicEnergyGrow

/-! From a strict drop to a positive strict drop. If a drop would
kill every high, translate that choice by one to get a pure run of
4s. A two-step ladder shortens any such run off multiples of five.
The exact divider handles multiples of five. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Energy
open Action (act below rep)
open Branch (sec)
open Scale (route unary)
set_option Elab.async false

theorem beforeDrop (w t : Tape) (h : mass (below w t) ≠ mass w) :
    ∃s i,s.length+1≤t.length ∧ mass (below w s)=mass w ∧
      mass (sec (below w s) i)<mass w := by
  induction t generalizing w with
  | nil => exact (h rfl).elim
  | cons j t ih =>
    by_cases z : ∃i,mass (sec w i)<mass w
    · obtain ⟨i,d⟩ := z
      exact ⟨[],i,by simp,rfl,d⟩
    have e (i : Digit) : mass w≤mass (sec w i) :=
      Nat.le_of_not_lt (fun d => z ⟨i,d⟩)
    have a := balance w j
    rw [flat e j,flat e (j-1)] at a
    have d := Nat.add_right_cancel a
    obtain ⟨s,i,l,u,v⟩ := ih (sec w j) (fun c => h (c.trans d))
    rw [d] at u v
    exact ⟨j::s,i,by simp;omega,u,v⟩

theorem rotate (v : Tape) (i : Digit) (h : mass (sec v i)=0) :
    sec v (i+1)=unary (mass v) := by
  induction v generalizing i with
  | nil => rfl
  | cons r v ih =>
    rw [first,mass.join] at h
    have a := (show ∀q d : Digit,mass (put q d)=0 →
        put (q+1) d=unary (put 0 d).length by decide) i r (by omega)
    rw [first,a,(show ∀q d : Digit,next (q+1) d=next q d+1 by decide),
      ih (next i r) (by omega),mass,unary,unary,unary,Action.rep.add]

theorem mass.repEq (w : Tape) (n : Nat) : mass (rep w n)=n*mass w := by
  induction n with
  | zero => rw [Nat.zero_mul];rfl
  | succ n ih => rw [rep,mass.join,ih,Nat.succ_mul,Nat.add_comm]

theorem mass.unary (n : Nat) : mass (Scale.unary n)=2*n := by
  rw [Scale.unary,repEq,Nat.mul_comm];rfl

def mark (q : Digit) : Nat := if q=3 then 1 else 0

theorem ladder (q : Digit) (m : Nat) :
    mass (sec (rep [2,3] m) q)+mark (q+phase m)=m+mark q := by
  induction m generalizing q with
  | zero =>
    rw [show q+phase 0=q from (show ∀x : Digit,x+phase 0=x by decide) q];rfl
  | succ m ih =>
    have step (u : Tape) : sec ([2,3]++u) q=[q+1]++sec u (q+1) := by
      rw [sec,send.append,(show ∀x : Digit,send x [2,3]=⟨x+1,[x+1]⟩ by decide)]
      rfl
    have a := (show ∀x : Digit,mass [x+1]+mark (x+1)=1+mark x by decide) q
    rw [rep,step,mass.join,phase.add,
      (show ∀x y : Digit,x+(y+1)=x+1+y by decide)]
    have d := ih (q+1)
    omega

theorem reduce (m : Nat) (h : 1<m) :
    ∃t : Tape,t.length≤35 ∧ 0<mass (below (unary m) t) ∧
      mass (below (unary m) t)<m := by
  by_cases z : 5∣m
  · obtain ⟨d,rfl⟩ := z
    have a := (Scale.many .pop d).2
    change below (unary (5*d)) (route .pop)=unary (1*d) at a
    refine ⟨route .pop,by decide,?_⟩
    rw [a,Nat.one_mul,mass.unary]
    omega
  have d : phase m ≠ 0 := fun c => z (Nat.dvd_of_mod_eq_zero (congrArg Fin.val c))
  let q : Digit := 3-phase m
  have a := ladder q m
  have b : mark (q+phase m)=1 ∧ mark q=0 :=
    (show ∀x : Digit,x≠0 → mark (3-x+x)=1 ∧ mark (3-x)=0 by decide) _ d
  have e : sec (unary m) 0=rep [2,3] m :=
    Branch.sec.rep (a:=[4]) (by unfold Branch.Quiet;decide) m 0
  refine ⟨[0,q],by simp,?_⟩
  change 0<mass (sec (sec (unary m) 0) q) ∧ mass (sec (sec (unary m) 0) q)<m
  rw [e]
  omega

end Rule30.ForwardLoom.Bobbin.Fifo.Energy
