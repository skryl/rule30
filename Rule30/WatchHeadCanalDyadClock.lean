import Rule30.WatchHeadCanalDyadSource

/-! The one fixed physical appendant table supports every launch
of a nonempty encoded word. An arbitrary-length installation stores
its payload contiguously below the header. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Dyad
open Flare.Retry
open Compass.Pulse (Word)
open Fast (Top Clock)

structure Plate where
  z : Nat
  shift : Nat
  high : z>>>shift=6

def store : Word → Nat
  | [] => 6
  | b::w => b.toNat ||| (store w <<< 1)

private theorem bit (b : Bool) (w : Word) (i : Nat) :
    (store (b::w)).testBit (i+1)=(store w).testBit i := by
  have u : b.toNat<2 := by cases b <;> decide
  rw [store,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_lt_two_pow
    (Nat.lt_of_lt_of_le u (show 2≤2^(i+1) by
      simpa using Nat.pow_le_pow_right (by decide : 0<2) (by omega : 1≤i+1))),
    Bool.false_or,decide_eq_true (by omega),Bool.true_and,Nat.add_sub_cancel]

theorem stored (w : Word) :
    store w>>>w.length=6 ∧ ∀i : Fin w.length,(store w).testBit i.val=w.get i := by
  induction w with
  | nil => exact ⟨rfl,fun i => Fin.elim0 i⟩
  | cons b w ih =>
    constructor
    · apply Nat.eq_of_testBit_eq
      intro i
      rw [List.length_cons,Nat.testBit_shiftRight,show w.length+1+i=w.length+i+1 by omega,
        bit,←Nat.testBit_shiftRight,ih.1]
    rintro ⟨i,l⟩
    cases i with
    | zero => cases b <;> simp [store,Nat.testBit_or,Nat.testBit_shiftLeft]
    | succ i =>
      rw [bit]
      exact ih.2 ⟨i,by simp at l;omega⟩

def stock (w : Word) : Plate := ⟨store w,w.length,(stored w).1⟩

def short (a b : Bool) : Plate :=
  ⟨fuel a b,57,by cases a <;> cases b <;> decide +kernel⟩

namespace Plate

variable (r : Plate) (w : Word)

theorem raw : Top (Anchor.put r.z) (42+↑r.shift) 6 := by
  have h := (Anchor.supply r.z).higher r.shift
  rw [r.high] at h
  exact h

def clock : Clock where
  x := Anchor.put r.z
  d := 42+↑r.shift
  P := 2
  E := Binary.age 0 (tape w)
  H := by
    simpa only [Int.natCast_zero,Int.add_zero] using
      (raw r).returns (k:=0) (P:=2) (by decide +kernel)
  B j := (42+↑r.shift-Anchor.inspect (2^(1+j))).toNat
  L j := by
    have s := Anchor.deep (2^(1+j))
    have b : 0≤(↑(2^(1+j):Nat):Int) := Int.ofNat_nonneg _
    rw [show 2*2^j=2^(1+j) by rw [Nat.pow_add],
      show 42+↑r.shift-↑(42+↑r.shift-Anchor.inspect (2^(1+j))).toNat=
        Anchor.inspect (2^(1+j)) by omega]
    exact Anchor.changed (Anchor.prepared _) _

theorem loaded : Binary.Loaded (clock r w) program := by
  have h : (List.ofFn fun i : Fin (Fast.raw program).length =>
      (6:Nat).testBit i.val)=Fast.raw program := by decide +kernel
  apply Eq.trans _ h
  unfold Binary.table
  apply congrArg List.ofFn
  funext i
  exact raw r i.val

theorem command (g : w≠[]) (k : Nat) :
    let c := clock r w
    let i := Binary.elapsed program (tape w) k
    let j := Binary.elapsed program (tape w) (k+1)
    let s := current w k
    Binary.State c s i ∧ Binary.parse c 4 (c.row i) k s.tape=true ∧
    i<j ∧ (∀d,Binary.Move c [2,2] (c.row i) d ↔ i+d=j) ∧
    Binary.State c (current w (k+1)) j := by
  obtain ⟨p,q,t,u,v,h,z⟩ := Binary.move (loaded r w) rfl (active g (k+1))
  dsimp only
  unfold current
  rw [Flare.Focus.Path.successor,←h]
  refine ⟨p,q,by omega,?_,z⟩
  intro d
  exact (v d).trans Nat.add_left_cancel_iff.symm

theorem rotation (g : w≠[]) (k : Nat) :
    let c := clock r w
    let i := Binary.elapsed program (tape w) (2*k)
    Binary.parse c 4 (c.row i) (2*k) (tape (rotate w k))=true := by
  have h := (command r w g (2*k)).2.1
  rw [phase] at h
  exact h

end Plate

theorem installed (w : Word) (i : Fin w.length) :
    ((stock w).clock w).x (42+↑i.val)=w.get i :=
  ((Anchor.supply (store w)) i.val).trans ((stored w).2 i)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Dyad
