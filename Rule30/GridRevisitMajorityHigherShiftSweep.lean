import Rule30.GridRevisitMajorityHigherShiftDock

/-!
The stationary computation leaves a second, count-relative sweep.
At terminal contact its leading nontrivial write is at the first
nonzero dyadic pin. All higher pins still encode the count. The time
origin of this second observation is data dependent.
-/
namespace Rule30.Grid.Revisit.Majority
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field
open Twin.Stage
set_option maxHeartbeats 7000000
set_option maxRecDepth 9000
set_option Elab.async false

namespace Higher.Shift.Sweep
open Field.Crystal
open Lever (tick power)
open Lever.Sweep.Patch (Break read)

def index (k : Nat) := Dial.pin source k

def write (x : Row) (p : Int) (j : Nat) :=
  Rule30.run x (tick j) (p+↑(tick j)-1-↑j)

def broken (x : Row) (p : Int) (t : Nat) :=
  Break (Rule30.run x (t+1)) (p+1-↑t)

structure Last (x : Row) (p : Int) (r i : Nat) : Prop where
  lead : x p=true
  side : x (p+1)=true
  data : ∀j<2*r,behind x p j=Dial.cell source i j

variable {x y : Row} {p q : Int} {f : Diagonal.Tape} {r i j k m u t : Nat}

theorem finish (h : Entry x p false (Dial.applyAt source i (stage r f))) :
    Last x p r i := by
  refine ⟨h.lead,h.side,?_⟩
  rw [h.stored]
  exact fillLocalMany (x:=stage r f) (y:=empty) (fun _ l => blank r f l) (Dial.route source i)

private theorem evolve (x : Row) (p : Int) (t : Nat) (l : 2*t≤j) :
    Rule30.run x t (p+↑t-1-↑j)=steps (behind x p) t j := by
  induction t generalizing j with
  | zero => simp [Rule30.run,steps,behind]
  | succ t ih =>
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 2≤j by omega)
    rw [Nat.add_comm 2 j,Rule30.run,Rule30.step,steps,push,localRule,
      show p+↑(t+1:Nat)-1-↑(j+2:Nat)-1=p+↑t-1-↑(j+2:Nat) by omega,
      show p+↑(t+1:Nat)-1-↑(j+2:Nat)+1=p+↑t-1-↑j by omega,
      show p+↑(t+1:Nat)-1-↑(j+2:Nat)=p+↑t-1-↑(j+1:Nat) by omega,
      ih (by omega),ih (by omega),ih (by omega)]

theorem cut (x : Row) (p : Int) (j : Nat) :
    write x p j=steps (behind x (p+2)) (tick j) (2+j) := by
  rw [←evolve _ _ _ (by unfold Lever.tick;omega),write]
  congr 1
  omega

private theorem after (x : Row) (p : Int) (j : Nat) :
    behind x (p+2) (2+j)=behind x p j := by
  rw [behind,behind];congr 1;omega

theorem Last.change (h : Last x p r i) (g : Last y q r u)
    (l : j<2*r) (e : ∀m<j,Dial.cell source i m=Dial.cell source u m) :
    (write x p j ^^ write y q j)=(Dial.cell source i j ^^ Dial.cell source u j) := by
  have a : ∀n<2+j,behind x (p+2) n=behind y (q+2) n := by
    intro n hn
    match n with
    | 0 =>
      simp [behind,show p+2-1=p+1 by omega,show q+2-1=q+1 by omega,h.side,g.side]
    | 1 =>
      simp [behind,show p+2-1-1=p by omega,show q+2-1-1=q by omega,h.lead,g.lead]
    | n+2 =>
      rw [Nat.add_comm n 2,after,after,h.data _ (by omega),g.data _ (by omega),e _ (by omega)]
  rw [cut,cut,Lever.stay a,after,after,h.data _ l,g.data _ l]

theorem Last.next (h : Last x p r i) (l : j<2*r)
    (z : ∀m<j,Dial.cell source i m=false) : write x p j=(!Dial.cell source i j) := by
  have a : behind x (p+2) 1=true := by rw [behind,show p+2-1-↑(1:Nat)=p by omega,h.lead]
  have c : Lever.Corridor (behind x (p+2)) 0 j true := by
    refine ⟨a,?_,?_⟩
    · rw [show 0+1=1 by rfl,a];rfl
    intro m hm
    rw [show 0+2=2 by rfl,after,h.data _ (by omega),z _ hm]
  rw [cut,(Lever.cross c).1,after,h.data _ l]
  simp

theorem check (x : Row) (p : Int) (t : Nat) :
    broken x p t ↔ write x p (2*t)=false ∨ write x p (2*t+1)=false := by
  have q (a b c d : Bool) :
      (localRule a b c,localRule b c d)≠Lever.Sweep.beat (c,d) ↔
      b=false ∨ a=false := by
    cases a <;> cases b <;> cases c <;> cases d <;> decide
  have o (x : Row) : Rule30.run x 1=Rule30.step x := rfl
  rw [broken,Break,Lever.Sweep.Patch.read,Lever.Sweep.Patch.read,o,Rule30.step,Rule30.step,
    show p+1-↑t-1+1=p+1-↑t by omega,show p+1-↑t-1=p-↑t by omega,
    q,write,write,
    show Lever.tick (2*t)=t+1 by unfold Lever.tick;omega,show Lever.tick (2*t+1)=t+1 by unfold Lever.tick;omega,
    show p+↑(t+1:Nat)-1-↑(2*t:Nat)=p-↑t by omega,
    show p+↑(t+1:Nat)-1-↑(2*t+1:Nat)=p-↑t-1 by omega]

theorem quiet (k m : Nat) (l : j<index k) : Dial.cell source (power k m) j=false := by
  rw [Dial.reduce source k _ _ l,power,Nat.mul_mod_right]
  rfl

theorem high (k m : Nat) : Dial.cell source (power k (2*m+1)) (index k)=true := by
  rw [power,Nat.mul_succ,show 2^k*(2*m)=power (k+1) m by
    rw [power,Nat.pow_succ,Nat.mul_assoc],show index k=Dial.pin source k from rfl,Dial.flip,
    quiet _ _ (Dial.inc source k)]
  rfl

theorem Last.first (h : Last x p r (power k (2*m+1))) (l : index k<2*r) :
    (∀j<index k,write x p j=true) ∧ write x p (index k)=false := by
  constructor
  · intro j hj
    rw [h.next (by omega) (fun n g => quiet _ _ (by omega)),quiet _ _ hj]
    rfl
  rw [h.next l (fun _ e => quiet _ _ e),high]
  rfl

theorem Last.interrupt (h : Last x p r (power k (2*m+1))) (l : index k<2*r) :
    (∀t<index k/2,¬broken x p t) ∧ broken x p (index k/2) := by
  have f := h.first l
  constructor
  · intro t g
    rw [check,f.1 _ (by omega),f.1 _ (by omega)]
    simp
  rw [check]
  by_cases e : 2*(index k/2)=index k
  · exact .inl (by rw [e];exact f.2)
  exact .inr (by rw [show 2*(index k/2)+1=index k by omega];exact f.2)

theorem Last.silent (h : Last x p r 0) (l : t<r) : ¬broken x p t := by
  have q (j : Nat) (e : j<2*r) : write x p j=true := by
    rw [h.next e (fun _ _ => rfl)]
    rfl
  rw [check,q _ (by omega),q _ (by omega)]
  simp

theorem Last.pin (h : Last x p r i) (g : Last y q r u) (l : index k<2*r)
    (e : i%2^k=u%2^k) :
    write x p (index k)=write y q (index k) ↔
    Dial.cell source i (index k)=Dial.cell source u (index k) := by
  have a := h.change g l (fun m hm => by
    rw [Dial.reduce source k i m hm,Dial.reduce source k u m hm,e])
  exact (by decide : ∀a b c d : Bool,(a ^^ b)=(c ^^ d) → (a=b ↔ c=d)) _ _ _ _ a

theorem Last.read (h : Last x p r i) (g : Last y q r u) (l : index k≤2*r) :
    (∀j<k,write x p (index j)=write y q (index j)) ↔ i%2^k=u%2^k := by
  rw [←Dial.decode (p:=source)]
  constructor
  · intro e
    induction k with
    | zero => intro j hj;omega
    | succ k ih =>
      have z : index k<index (k+1) := Dial.inc source _
      have d := ih (by omega) (fun j hj => e j (by omega))
      intro j hj
      by_cases f : j=k
      · subst j
        exact (h.pin g (by omega) (Dial.decode.mp d)).mp (e k (by omega))
      exact d j (by omega)
  intro e j hj
  exact (h.pin g (Nat.lt_of_lt_of_le (Dial.monotone source hj) l)
    ((Dial.decode (p:=source)).mp (fun m hm => e m (Nat.lt_trans hm hj)))).mpr (e j hj)

end Higher.Shift.Sweep

end Rule30.Grid.Revisit.Majority
