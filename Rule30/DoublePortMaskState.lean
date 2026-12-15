import Rule30.DoublePortMaskCode
import Rule30.DoubleGuardCore

/-!
Every table has the same drift. After 16 commands A returns with
opposite B parity. On two successive passes the C debits are
complementary at each phase, for any table.
-/
namespace Rule30.Double.Mask
open Rotor.Front.Pair.Compass.Four (sweep)

def prev (m : Table) (s : State) : State :=
  {s.prev with c := s.c+(s.prev.p ^^ m s.prev.a).toNat}

@[simp] theorem step_prev (m : Table) (s : State) : step m (prev m s)=s := by
  change State.mk s.prev.next.a s.prev.next.b
    (s.c+(s.prev.p ^^ m s.prev.a).toNat-(s.prev.p ^^ m s.prev.a).toNat)=s
  simp

@[simp] theorem prev_step (m : Table) (s : State) : prev m (step m s)=s := by
  change State.mk s.next.prev.a s.next.prev.b
    (s.c-(s.p ^^ m s.a).toNat+(s.next.prev.p ^^ m s.next.prev.a).toNat)=s
  simp

theorem step_bounds (m : Table) (s : State) :
    ((step m s).b=s.b ∨ (step m s).b=s.b-1) ∧
    ((step m s).c=s.c ∨ (step m s).c=s.c-1) := by
  refine ⟨s.step_bounds.1,?_⟩
  simp only [step]
  cases (s.p ^^ m s.a) <;> simp

theorem shift_step (m : Table) (s : State) (i j : Int) :
    step m (s.shift i j)=(step m s).shift i j := by
  have p : (s.shift i j).p=s.p := by
    simp only [State.p,State.shift,show (s.b+2*i)%2=s.b%2 by omega]
  rw [step,State.shift_next,p]
  simp only [step,State.shift]
  congr 1 <;> omega

theorem shift_run (m : Table) (s : State) (i j : Int) (n : Nat) :
    iterateSource (step m) (s.shift i j) n=(iterateSource (step m) s n).shift i j := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => rw [iterateSource,iterateSource,shift_step,ih]

private theorem shared (m : Table) (s r : State) (a : s.a=r.a) (b : s.b=r.b) (n : Nat) :
    (iterateSource (step m) s n).a=(iterateSource State.next r n).a ∧
    (iterateSource (step m) s n).b=(iterateSource State.next r n).b := by
  induction n generalizing s r with
  | zero => exact ⟨a,b⟩
  | succ n ih =>
    rw [iterateSource,iterateSource]
    apply ih <;> simp only [step,State.next,a,b]

theorem step16 (m : Table) (s : State) :
    (iterateSource (step m) s 16).a=s.a ∧ (iterateSource (step m) s 16).b=s.b-15 := by
  have small : ∀ a : Fin 16, ∀ p : Bool,
      (iterateSource State.next ⟨a,p.toNat,0⟩ 16).a=a ∧
      (iterateSource State.next ⟨a,p.toNat,0⟩ 16).b=(p.toNat:Int)-15 := by
    decide +kernel
  have e : (s.p.toNat:Int)+2*(s.b/2)=s.b := by
    by_cases h : s.b%2=1 <;> simp [State.p,h] <;> omega
  have q : (⟨s.a,s.p.toNat,0⟩ : State).shift (s.b/2) s.c=s := by simp [State.shift,e]
  have h := shared m s _ (congrArg State.a q.symm) (congrArg State.b q.symm) 16
  rw [State.shift_run] at h
  obtain ⟨a,b⟩ := small s.a s.p
  simp only [State.shift,a,b] at h
  exact ⟨h.1,by omega⟩

private theorem paired (m : Table) (s r : State) (a : s.a=r.a) (b : r.b=s.b-15)
    (n : Nat) :
    (iterateSource (step m) s n).c+(iterateSource (step m) r n).c=s.c+r.c-n := by
  induction n generalizing s r with
  | zero => simp [iterateSource]
  | succ n ih =>
    have p : r.p=(!s.p) := by
      by_cases e : s.b%2=1 <;> simp [State.p,b,e] <;> omega
    have c := ih (step m s) (step m r) (by simp [step,State.next,a])
      (by simp only [step,State.next,a,b];omega)
    rw [iterateSource,iterateSource,c]
    simp only [step,p,← a]
    cases s.p <;> cases m s.a <;> simp <;> omega

private theorem append (m : Table) (s : State) (n k : Nat) :
    iterateSource (step m) (iterateSource (step m) s n) k=
      iterateSource (step m) s (n+k) := by
  induction n generalizing s with
  | zero => rw [Nat.zero_add,iterateSource]
  | succ n ih => rw [iterateSource,Nat.succ_add,iterateSource,ih]

theorem step32 (m : Table) (s : State) :
    iterateSource (step m) s 32=⟨s.a,s.b-30,s.c-16⟩ := by
  have r := shared m s s rfl rfl 32
  rw [s.next32] at r
  have c := paired m s _ (step16 m s).1.symm (step16 m s).2 16
  rw [append,show 16+16=32 by decide] at c
  cases h : iterateSource (step m) s 32 with
  | mk a b d =>
    rw [h] at r c
    change a=s.a ∧ b=s.b-30 at r
    have e : d=s.c-16 := by simp only at c; omega
    rw [r.1,r.2,e]

theorem read (m : Table) (s : State) :
    Port.readA (code m s)=s.a.val ∧ (code m s).testBit 1=s.p :=
  (port m s).read

theorem a_of_code {m : Table} {s r : State} (h : code m s=code m r) : s.a=r.a := by
  apply Fin.ext
  rw [← (read m s).1,h,(read m r).1]

theorem code_steps (m : Table) (s : State) (n : Nat) :
    sweep 1 (code m s) (64*n)=code m (iterateSource (step m) s n) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ,Nat.add_comm,← power_sweep,power_plus,power_sweep 64,
      code_step,power_sweep,ih,iterateSource]

theorem step_base (s : State) : step base s=s.next := rfl
theorem prev_base (s : State) : prev base s=s.prev := rfl

theorem port_base (s : State) : port base s=s.port := by
  have f : ∀ a : Fin 16, bias base a=false := by decide +kernel
  simp [port,adjust,f,show twist base=false by decide +kernel]

theorem code_base (s : State) : code base s=s.code := by rw [code,port_base];rfl

end Rule30.Double.Mask
