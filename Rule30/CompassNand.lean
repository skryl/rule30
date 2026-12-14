import Rule30.CompassExterior

/-!
A data bit and an arbitrary count meet in a five-tick NAND.
The output then rebuilds one of the two counter signals. Every
part of the unused tape is identical on both outcomes.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Port
open Motion (Tape Left)
open Ruler Dispatch

def put (a : Bool) (w : Tape) : Nat → Nat → Bool
  | 0 => fun t => (if a then 10 else 21 : Nat).testBit t
  | 1 => fun t => (if a then 12 else 10 : Nat).testBit t
  | n+2 => makeColumn 5 (arm w n) (put a w (n+1)) (put a w n)

def contact (a : Bool) (w : Tape) : Tape
  | 0 => false
  | n+1 => put a w n 0

def resultBit (a : Bool) (c : Nat) := !(a && decide (c≠0))

def joinWord (a z : Bool) : Nat :=
  (if a then 0 else 2) ||| ((if z then 317 else 469) <<< 3)

variable {a : Bool} {c : Nat} {w : Tape} {x : Row}

private theorem shortRecord (h : Record c x) :
    Fits x 0 10 (if c=0 then 317 else 469) := by
  by_cases e : c=0
  · subst c
    intro j hj
    rw [if_pos rfl,show (0:Int)=gap 0 by decide,h.2.1 j (show j<(form 0).span by change j<25;omega)]
    exact (show LowEq (form 0).word 317 10 by decide).read _ hj
  intro j hj
  have u : ∀ j : Fin 10, stock 0 j.val=(469:Nat).testBit j.val := by decide +kernel
  rw [if_neg e,h.1 _ (by omega) (by rw [gap,if_neg e];omega),Int.zero_add]
  exact u ⟨j,hj⟩

private theorem startWord (h : Ready c (contact a w) x) :
    Fits x (-3) 13 (joinWord a (decide (c=0))) := by
  have e : Fits x (-3) 3 (if a then 0 else 2) := by
    intro i hi
    have v := h.2 (2-i)
    rw [show (-1:Int)-↑(2-i:Nat)= -3+i by omega] at v
    rw [v]
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;> cases a <;> rfl
  have s := shortRecord h.1
  simp only [joinWord,decide_eq_true_eq]
  exact e.join s (by split <;> decide)

private theorem smallPass {i n t : Nat} {j : Int} {u : Nat}
    (h : Fits x j n u) (lo : 2*t+i<n) :
    frame x t (j+i)=(evolve u t).testBit i := by
  induction t generalizing i with
  | zero => rw [origin,evolve,h _ (by omega)]
  | succ t ih =>
    rw [add,tick,evolve_add,show evolve (evolve u t) 1=E (evolve u t) by rfl,E_bit,
        show j+i+1=j+↑(i+1:Nat) by omega,show j+i+2=j+↑(i+2:Nat) by omega,
        ih (by omega),ih (by omega),ih (by omega)]

theorem Ready.common (h : Ready c (contact a w) x) (t : Nat) (lt : t<5) :
    frame x t (-2)=put a w 0 t ∧ frame x t (-3)=put a w 1 t := by
  have k : ∀ a z : Bool, ∀ t : Fin 5,
      (evolve (joinWord a z) t.val).testBit 1=(if a then 10 else 21 : Nat).testBit t.val ∧
      (evolve (joinWord a z) t.val).testBit 0=(if a then 12 else 10 : Nat).testBit t.val := by
    decide +kernel
  rw [show (-2:Int)= -3+↑(1:Nat) by decide,
      smallPass (t:=t) (startWord h) (by omega),
      show (-3:Int)= -3+↑(0:Nat) by decide]
  have v := smallPass (i:=0) (t:=t) (startWord h) (by omega)
  rw [Int.natCast_zero,Int.add_zero] at v
  simpa only [Int.natCast_zero,Int.add_zero,v,put] using k a (decide (c=0)) ⟨t,lt⟩

theorem Ready.gate (h : Ready c (contact a w) x) :
    x (-2)=(!a) ∧ x 3=decide (c=0) ∧ run x 4 1=false ∧
    run x 4 2=(!a) ∧ run x 4 3=decide (c=0) ∧ run x 5 2=resultBit a c := by
  have e := h.common 4 (by decide)
  change run x 4 2=_ ∧ run x 4 1=_ at e
  have d := (h.common 0 (by decide)).1
  rw [origin] at d
  have v : run x 4 3=decide (c=0) := by
    have u := smallPass (i:=2) (t:=4) (startWord h) (by decide)
    have r : ∀ a z : Bool, (evolve (joinWord a z) 4).testBit 2=z := by decide +kernel
    rw [r] at u
    exact u
  have g : run x 4 1=false ∧ run x 4 2=(!a) ∧ x (-2)=(!a) := by
    cases a <;> exact ⟨e.2,e.1,d⟩
  refine ⟨g.2.2,h.1.zero,g.1,g.2.1,v,?_⟩
  change (run x 4 1 ^^ (run x 4 2 || run x 4 3))=_
  rw [g.1,g.2.1,v,resultBit,decide_not]
  cases a <;> cases decide (c=0) <;> decide

theorem Ready.columns (h : Ready c (contact a w) x)
    {t : Nat} (le : t≤5) (n : Nat) :
    frame x t (-4-n)=put a w (n+2) t := by
  induction t generalizing n with
  | zero =>
    rw [origin,show (-4:Int)-n= -1-↑(n+2+1:Nat) by omega,h.2,contact]
  | succ t ih =>
    have prev (m : Nat) : frame x t (-2-m)=put a w m t := by
      match m with
      | 0 => exact (h.common t (by omega)).1
      | 1 => exact (h.common t (by omega)).2
      | m+2 =>
        rw [show (-2:Int)-↑(m+2:Nat)= -4-m by omega]
        exact ih (by omega) m
    rw [add,tick,ih (by omega),show (-4:Int)-n+1= -2-↑(n+1:Nat) by omega,
        show (-4:Int)-n+2= -2-n by omega,prev,prev]
    conv => rhs;rw [put,Dispatch.makeColumn.step _ _ _ _ (by omega)]
    rw [put]

theorem Ready.outbound (h : Ready c (contact a w) x) :
    Left (run x 5) 1 (arm w) := by
  intro n
  have e := h.columns (t:=5) (Nat.le_refl _) n
  rw [put,Dispatch.makeColumn.end_at,frame,show (-4:Int)-n+↑(5:Nat)=1-n by omega] at e
  exact e

theorem Ready.write (h : Ready c (contact a w) x) :
    Ready (resultBit a c).toNat w (shift (run x 843) (-147)) := by
  have e := boot (j:=2) h.outbound
  rw [h.gate.2.2.2.2.2,resumed,← run_add] at e
  exact e

end Rule30.Rotor.Front.Pair.Compass.Port
