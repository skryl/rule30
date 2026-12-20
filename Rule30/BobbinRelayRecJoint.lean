import Rule30.BobbinRelayShadowProgram

/-!
A seventeen-cell transfer between successive scan depths. One raw
output, alone, is enough to redirect the next computation. The
remaining tape is recovered exactly and can use this interface again.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rec
open RingScan Carry Shadow.Control
set_option Elab.async false

def concat (a : Tape) (n : Nat) (b : Tape) : Tape :=
  fun i => if i<n then a i else b (i-n)

theorem tail (a b : Tape) (n : Nat) : drop (concat a n b) n=b := by
  funext i
  rw [drop,concat,if_neg (by omega),show n+i-n=i by omega]

theorem split (x : Tape) (n m : Nat) : drop x (n+m)=drop (drop x n) m := by
  funext i
  simp [drop,Nat.add_assoc]

theorem matched {x y : Tape} {m : Nat} (h : ∀ j<m,x j=y j)
    (s : Carry) (i : Nat) (le : i≤m) : carry s x i=carry s y i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [carry,carry,ih (by omega),h _ le]

theorem same {x y : Tape} {m : Nat} (h : ∀ j<m,x j=y j)
    (s : Carry) (i : Nat) (lt : i<m) : send s x i=send s y i :=
  congrArg Carry.bit (matched h s _ lt)

def adapter : Tape := fun i => (0x19066:Nat).testBit i
def joint (s : Tape) := concat adapter 17 (push s)

theorem table (q v : Bool) (r : Carry) :
    carry (key q) adapter 17=cold ∧
    send (key q) adapter 9=q ∧
    carry r (replace (send (key q) adapter) 9 v) 17=key v := by
  cases r <;> decide +revert +kernel

structure Entry (x : Tape) (n : Nat) (q : Bool) (s : Tape) : Prop where
  signal : state x n=key q
  stock : drop x n=s

variable {x s : Tape} {n : Nat} {q : Bool}

theorem localHeader (h : Entry x n q (joint s)) (i : Nat) (hi : i<17) :
    drop (scan x) n i=send (key q) adapter i := by
  rw [handover,h.signal,h.stock]
  exact same (m:=17) (fun _ l => if_pos l) _ _ hi

theorem release (h : Entry x n q (joint s)) : state x (n+17)=cold := by
  rw [along,h.signal,h.stock]
  exact (matched (m:=17) (fun _ l => if_pos l) _ _ (Nat.le_refl _)).trans
    (table q false cold).1

theorem read (h : Entry x n q (joint s)) : scan x (n+9)=q :=
  (localHeader h 9 (by decide)).trans (table q false cold).2.1

theorem remaining (h : Entry x n q (joint s)) : drop (scan x) (n+17)=s := by
  rw [handover,release h,split,h.stock,joint,tail,Shadow.Control.initial,recover]

theorem switch (h : Entry x n q (joint s)) (v : Bool) :
    Entry (replace (scan x) (n+9) v) (n+17) v s := by
  constructor
  · have beforeEdit : state (replace (scan x) (n+9) v) n=state (scan x) n :=
      before (fun _ l => if_neg (by omega))
    have atEdit (i : Nat) (hi : i<17) :
        drop (replace (scan x) (n+9) v) n i=replace (send (key q) adapter) 9 v i := by
      rw [drop,replace,replace]
      by_cases e : i=9
      · subst i;simp
      rw [if_neg e,if_neg (by omega)]
      exact localHeader h i hi
    rw [along,beforeEdit,matched atEdit _ _ (Nat.le_refl _)]
    exact (table q v _).2.2
  · have e : drop (replace (scan x) (n+9) v) (n+17)=drop (scan x) (n+17) := by
      funext i
      exact if_neg (by omega : n+17+i≠n+9)
    rw [e,remaining h]

theorem advance (h : Entry x n q (joint s)) : Entry (scan x) (n+17) q s := by
  have e : replace (scan x) (n+9) q=scan x := by
    funext i
    rw [replace]
    split
    · subst i;exact (read h).symm
    rfl
  exact e ▸ switch h q

end Rule30.ForwardLoom.Bobbin.Relay.Rec
