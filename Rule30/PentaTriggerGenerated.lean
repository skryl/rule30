import Rule30.PentaTriggerDelay

namespace Rule30.Penta.Trigger
open HiddenTile.Ivy.Fifo (Word line)
open ForwardLoom.Bobbin.Fifo (scan phase)
set_option Elab.async false
variable {P u v w a b i j : Tape} {q : Bool} {k n : Nat}

def date (P u v : Tape) (q : Bool) (k n : Nat) := Binary.stamp P (input q u v k) n

theorem before (P u v : Tape) (q : Bool) (k n : Nat) (a : n≤k) :
    Binary.read P (input q u v k) (date P u v q k n)=layer q u v (k-n) := by
  rw [date,Binary.exact]
  have h := progress P u v q (k-n) n
  rwa [Nat.sub_add_cancel a] at h

theorem aligned (P u v : Tape) (q : Bool) (k n : Nat) (a : n≤k) :
    phase (date P u v q k (n+1))=destination (k-n) := by
  unfold date
  rw [Binary.stamp,←scan.write,←Binary.read,←date,before _ _ _ _ _ _ a]
  rfl

theorem written (P u v : Tape) (q : Bool) (k n : Nat) (a : n≤k) :
    ∃tail,line (Binary.source P) (input q u v k) (date P u v q k (n+1))=q::tail := by
  rw [date,Binary.stamp,Binary.produced,←date,before _ _ _ _ _ _ a]
  obtain ⟨r,e⟩ := first u v (k-n)
  rw [layer,e]
  cases q <;> exact ⟨_,rfl⟩

def record (q : Bool) (u v : Tape) (k : Nat) := fun n =>
  if n=k then (⟨0,load q u v⟩ : State) else layer q u v (k-(n+1))

theorem readout (P u v : Tape) (q : Bool) (k n : Nat) (a : n≤k) :
    Binary.read P (input q u v k) (date P u v q k (n+1))=record q u v k n := by
  by_cases z : n=k
  · subst n
    rw [record,if_pos rfl,date,Binary.exact,turns,after,one]
  rw [record,if_neg z,before _ _ _ _ _ _ (by omega)]

theorem replace {tail : Word} (q r : Bool) (p c : Digit)
    (h : scan p (q::tail)=⟨c,optional q p++w⟩) :
    scan p (r::tail)=⟨c,optional r p++w⟩ := by
  cases q <;> cases r <;>
    simp only [scan,ForwardLoom.Bobbin.Fifo.pre,optional,List.nil_append,
      List.cons_append,Bool.false_eq_true,↓reduceIte,ForwardLoom.Bobbin.Fifo.State.mk.injEq,
      List.cons.injEq,true_and] at * <;> exact h

theorem exchange {tail : Word} (q r : Bool) (u v : Tape) (k n : Nat) (l : n≤k)
    (h : scan (destination (k-n)) (q::tail)=record q u v k n) :
    scan (destination (k-n)) (r::tail)=record r u v k n := by
  by_cases e : n=k
  · simp only [record,e,↓reduceIte,Nat.sub_self,load] at *
    exact replace q r 1 0 h
  simp only [record,if_neg e,layer] at *
  have f : destination (k-n)=0 := if_neg (by omega)
  rw [f] at h ⊢
  exact replace q r 0 _ h


def restart (d : Digit) (r : Bool) (tail : Word) := List.replicate d.val false ++ r::tail

theorem skip (d : Digit) (r : Bool) (tail : Word) :
    scan 0 (restart d r tail)=scan d (r::tail) := by
  have e : ∀d : Digit, scan 0 (List.replicate d.val false)=⟨d,[]⟩ := by decide +kernel
  rw [restart,scan.append,e]
  rfl

theorem switch {tail : Word} (r : Bool) (a : n≤k)
    (e : line (Binary.source P) (input q u v k) (date P u v q k (n+1))=q::tail) :
    (∃t,line (Binary.source P) (restart (destination (k-n)) r tail) t=[]) ↔
      drains P ⟨0,if r then v else u⟩ := by
  have h := readout P u v q k n a
  rw [Binary.read,e,aligned _ _ _ _ _ _ a] at h
  rw [Binary.halt,skip,exchange q r u v k n a h,←readout P u v r k n a,
    date,Binary.exact,←advance,←Binary.halt,result]

end Rule30.Penta.Trigger
