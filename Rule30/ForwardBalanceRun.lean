import Rule30.ForwardBalanceLocal

/-!
A return invariant for arbitrary initialized registers, at every
visit. The entire updated triple survives the return. In particular
a permanent change to B selects a different update of C.
-/
namespace Rule30.ForwardBalance
open RingScan ForwardReach
open ForwardWall (Through flipSite earlier)

def Triple.advance (v : Triple) (carry : Bool) : Nat → Triple
  | 0 => v
  | k+1 => (v.advance carry k).balance carry

def Triple.value (v : Triple) := v.a.toNat+2*v.c.toNat

def Triple.reprogram (v : Triple) : Triple := ⟨v.a,!v.b,v.c⟩

def Place.visit (s : Place) (z : Tape) (k : Nat) := steps z (s.period*k)

def Place.measure (s : Place) (x z : Tape) (k : Nat) := s.input x (s.visit z k)

theorem Triple.hold (v : Triple) (carry : Bool) (k : Nat) :
    (v.advance carry k).b=v.b := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih

theorem Triple.direction (v : Triple) :
    (v.balance true).value=(v.value+(if v.b then 1 else 3))%4 := by
  rcases v with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> decide +kernel

theorem Triple.enable (v : Triple) :
    (v.balance false).c=(v.c ^^ !v.b) := by
  simp [balance]

theorem Triple.repeat (v : Triple) (carry : Bool) :
    v.advance carry 2=⟨v.a,v.b,v.c ^^ carry⟩ ∧ v.advance carry 4=v := by
  rcases v with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> cases carry <;> decide +kernel

theorem Triple.fresh (v : Triple) (carry : Bool) :
    (v.balance carry).a=v.write.a ∧ (v.balance carry).b=v.b ∧
    v.write.gate.c=(v.c ^^ ((!v.a) && (!v.b))) := ⟨rfl,rfl,rfl⟩

theorem Triple.opposite (v : Triple) (carry : Bool) (k : Nat) :
    let a := v.advance carry k
    let b := v.reprogram.advance carry k
    a.a=b.a ∧ a.b=(!b.b) ∧
    (a.c ^^ (a.balance carry).c)=(!(b.c ^^ (b.balance carry).c)) := by
  have p : (v.advance carry k).a=(v.reprogram.advance carry k).a := by
    induction k with
    | zero => rfl
    | succ k ih => exact congrArg (!·) ih
  dsimp only
  have q : (v.advance carry k).b=(!(v.reprogram.advance carry k).b) := by
    rw [hold,hold,reprogram,Bool.not_not]
  refine ⟨p,q,?_⟩
  simp [balance,p,q,Bool.xor_assoc,Bool.not_xor]

variable {x z w : Tape} {s : Place}

theorem Place.advance (s : Place) (z : Tape) (k : Nat) :
    s.visit z (k+1)=steps (s.visit z k) s.period := by
  rw [visit,Nat.mul_succ,steps_add]
  rfl

theorem Circuit.retain (h : Circuit x s) (a : Through z x s.d) (k : Nat) :
    Through (s.visit z k) x s.d := by
  induction k with
  | zero => rw [Place.visit,Nat.mul_zero,steps];exact a
  | succ k ih => rw [Place.advance];exact h.refresh ih

theorem Circuit.returning (h : Circuit x s) (a : Through z x s.d) (k : Nat) :
    s.measure x z (k+1)=s.done x (s.visit z k) := by
  rw [Place.measure,Place.advance,h.reloaded (h.retain a k)]

theorem Circuit.future (h : Circuit x s) (a : Through z x s.d) (k : Nat) :
    s.measure x z k=(s.input x z).advance (s.carry x) k := by
  induction k with
  | zero => rw [Place.measure,Place.visit,Nat.mul_zero,steps,Triple.advance]
  | succ k ih =>
    rw [h.returning a,(h.operation (h.retain a k)).2.2,Triple.advance,←ih]
    rfl

theorem Circuit.permanent (h : Circuit x s) (a : Through z x s.d) (k : Nat) :
    let v := s.visit z k
    let b := (s.input x z).b
    (s.input x v).b=b ∧ (s.written x v).b=b ∧ (s.result x v).b=b ∧ (s.done x v).b=b := by
  have t := h.future a k
  have u := congrArg Triple.b t
  rw [Triple.hold] at u
  have j := h.operation (h.retain a k)
  dsimp only
  rw [j.2.1,j.1,j.2.2]
  exact ⟨u,u,u,u⟩

/-- Arbitrary replacement at a load. Every future visit uses the
same arithmetic on the replacement. -/
theorem Circuit.resume (h : Circuit x s) (e : Through w (steps x (s.load x)) s.d) (k : Nat) :
    read (steps w (s.period*k)) s.d=(read w s.d).advance (s.carry x) k := by
  have a : Through (passes w (s.load x)) x s.d :=
    lift (s:=s) (x:=x) (z:=x) (fun _ _ => rfl) e
  have u := h.future a k
  unfold Place.measure Place.visit Place.input at u
  rw [←steps_add,Nat.add_comm,steps_add,cancel] at u
  exact u

theorem Circuit.edit_program (h : Circuit x s) (k : Nat) :
    let t := steps x (s.load x)
    let z := flipSite t (s.d+2)
    let readAt := fun y j => read (steps y (s.period*j)) s.d
    let one := readAt t k
    let two := readAt z k
    one.a=two.a ∧ one.b=(!two.b) ∧
    (one.c ^^ (readAt t (k+1)).c)=(!(two.c ^^ (readAt z (k+1)).c)) := by
  let t := steps x (s.load x)
  let z := flipSite t (s.d+2)
  have u : Through t (steps x (s.load x)) s.d := fun _ _ => rfl
  have v : Through z (steps x (s.load x)) s.d := earlier _ (by omega)
  have b : read z s.d=(read t s.d).reprogram := by
    simp [z,read,take,cells,flipSite,Triple.reprogram]
  dsimp only
  rw [h.resume u k,h.resume v k,h.resume u (k+1),h.resume v (k+1),b]
  exact Triple.opposite _ _ _

theorem Circuit.edit_written (h : Circuit x s) (a : Through z x s.d) :
    let t := steps z (s.write x)
    let v := read t s.d
    let f := fun i => read (steps (flipSite t (s.d+i)) (s.test x-s.write x)) s.d
    (f 1).c=((s.result x z).c ^^ !v.b) ∧
    (f 2).c=((s.result x z).c ^^ v.a) := by
  let t := steps z (s.write x)
  have e (j : Nat) (b : 0<j) :
      Through (flipSite t (s.d+j)) (steps x (s.write x)) s.d :=
    fun i u => (earlier t (show s.d<s.d+j by omega) i u).trans (a.time _ i u)
  dsimp only
  rw [h.tested (e 1 (by decide)),h.tested (e 2 (by decide)),(h.operation a).2.1]
  change (read (flipSite t (s.d+1)) s.d).gate.c=
    ((read t s.d).gate.c ^^ !(read t s.d).b) ∧
    (read (flipSite t (s.d+2)) s.d).gate.c=((read t s.d).gate.c ^^ (read t s.d).a)
  simp [read,take,cells,flipSite,Triple.gate]
  all_goals cases t (s.d+1) <;> cases t (s.d+2) <;> simp

end Rule30.ForwardBalance
