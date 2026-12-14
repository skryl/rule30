import Rule30.Quad.CommandWatch

/-!
Fixed periodic tails for one cyclic program and all finite words.
The machine observes one specified opcode and one polarity of
the incoming bit. A full transition takes exactly 272 ticks.
-/
namespace Rule30.Quad.Command
open Compact (Suffix input)

structure State where
  program : Program
  bit : Bool
  word : Nat

def next (s : State) : State :=
  ⟨s.program.rotate, apply s.program.op s.bit (s.word.testBit 6), cycle s.program.op s.word⟩

def done (op : Op) (p : Bool) (s : State) := s.program.op=op ∧ s.bit=p

def simulation (op : Op) (p : Bool) : Simulation next (done op p) (watch op p) where
  Rel s x := Input x s.program.wire s.bit ∧ Suffix x 1 s.word
  finish := by
    rintro s x ⟨h,_⟩ z
    rw [s.program.begin] at h
    exact ⟨0,h.watch.mpr z⟩
  advance := by
    rintro s x ⟨h,d⟩ z
    refine ⟨272,by decide,?_,?_⟩
    · have a : s.word.testBit 6=x 7 := d 6
      rw [s.program.begin] at h
      simp only [next,a]
      exact ⟨h.round,h.cycle d⟩
    intro j hj e
    obtain ⟨n,t,r⟩ := (timed h _ _ _).mp e
    rw [show n=0 by omega,starts h] at r
    exact z r

def payload (p : Bool) (u : Nat) := 32*(!p).toNat ||| (u <<< 6)

def seed (P : Program) (p : Bool) (u : Nat) : Row := fun i =>
  if i≤0 then P.wire (-i).toNat else (payload p u).testBit (i-1).toNat

def initial (P : Program) (p : Bool) (u : Nat) : State := ⟨P,p,payload p u⟩

theorem suffix (P : Program) (p : Bool) (u : Nat) :
    Suffix (seed P p u) 1 (payload p u) := by
  intro i
  rw [seed,if_neg (by omega),show (1+↑i-1:Int).toNat=i by omega]

theorem prepared (P : Program) (p : Bool) (u : Nat) : Input (seed P p u) P.wire p := by
  apply make
  · intro i
    rw [seed,if_pos (by omega),show (-(0-↑i:Int)).toNat=i by omega]
  · rw [seed,if_neg (by decide),payload,Nat.testBit_or,Nat.testBit_shiftLeft,
      decide_eq_false (by decide),Bool.false_and,Bool.or_false]
    cases p <;> decide
  intro i lo hi
  rw [seed,if_neg (by omega),payload,Nat.testBit_or,Nat.testBit_shiftLeft,
    decide_eq_false (by omega),Bool.false_and,Bool.or_false]
  have z : ∀ j : Fin 5, (32*(!p).toNat).testBit j.val=false := by decide +revert
  exact z ⟨(i-1).toNat,by omega⟩

theorem present (P : Program) (p : Bool) (u : Nat) (op : Op) (b : Bool) :
    (simulation op b).Rel (initial P p u) (seed P p u) :=
  ⟨prepared P p u,suffix P p u⟩

theorem correct (P : Program) (p : Bool) (u : Nat) (op : Op) (b : Bool) :
    Halts next (done op b) (initial P p u) ↔ (watch op b).eventually (seed P p u) :=
  (simulation op b).correct (present P p u op b)

def encoding (P : Program) (b : Bool) (k p : Nat) (hp : 0<p) : Encoding where
  left := ⟨List.ofFn (fun i : Fin p => P.wire (k+i.val)),by
    rw [List.length_ofFn];exact hp⟩
  right := ⟨[false],by decide⟩
  start _ := 1-k
  data w := List.ofFn fun i : Fin (k+1+(payload b (input w)).log2) =>
    seed P b (input w) (1-k+i.val)

private theorem wrap {P : Program} {k p : Nat} (hp : 0<p)
    (e : ∀ i≥k, P.wire (i+p)=P.wire i) (n : Nat) :
    P.wire (k+n)=P.wire (k+n%p) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases small : n<p
    · rw [Nat.mod_eq_of_lt small]
    let j := n-p
    have h : j+p=n := Nat.sub_add_cancel (by omega)
    have u := Nat.add_mod_right j p
    rw [h] at u
    rw [show k+n=k+j+p by omega,e _ (by omega),ih j (by omega),u]

theorem physical (P : Program) (b : Bool) (k p : Nat) (hp : 0<p)
    (e : ∀ i≥k, P.wire (i+p)=P.wire i) (w : List Bool) :
    (encoding P b k p hp).row w=seed P b (input w) := by
  funext i
  simp only [Encoding.row,encoding,List.length_ofFn]
  split
  · simp only [Period.read,List.get_eq_getElem,List.getElem_ofFn,List.length_ofFn]
    rw [←wrap hp e,seed,if_pos (by omega)]
    congr 1
    omega
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    congr 1
    omega
  rw [seed,if_neg (by omega)]
  have h := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
    (Nat.lt_log2_self (n:=payload b (input w)))
    (Nat.pow_le_pow_right (show 0<2 by decide) (show
      (payload b (input w)).log2+1 ≤ (i-1).toNat by omega)))
  simpa [Period.read] using h

theorem encoded (P : Program) (b : Bool) :
    ∃ k p : Nat, ∃ hp : 0<p, k+p ≤ (circuit P.ops).state.count ∧
      ∀ w op c, (simulation op c).Rel (initial P b (input w)) ((encoding P b k p hp).row w) := by
  obtain ⟨k,p,hp,bd,e⟩ := P.periodic
  refine ⟨k,p,hp,bd,fun w op c => ?_⟩
  rw [physical P b k p hp e]
  exact present P b (input w) op c

end Rule30.Quad.Command
