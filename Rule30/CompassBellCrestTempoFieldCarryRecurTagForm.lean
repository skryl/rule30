import Rule30.CompassBellCrestTempoFieldCarryRecurTagSecond

/-! A closed form for every next physical pair. After the data
run out this invariant consumes the generated H groups forever. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Recur.Tag
open Pulse (Word)

def hs : Nat → Word
  | 0 => []
  | n+1 => H++hs n

theorem hsAppend (m n : Nat) : hs (m+n)=hs m++hs n := by
  induction m with
  | zero => simp [hs]
  | succ m ih => rw [Nat.succ_add,hs,hs,ih,List.append_assoc]

theorem hsLength (m : Nat) : (hs m).length=32*m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [hs,List.length_append,ih,show H.length=32 by rfl]
    omega

theorem consume (p : Nat) (u v : Word) :
    go (cfg p (u++v)) u.length=cfg (p+u.length) (v++batch p u) := by
  induction u generalizing p v with
  | nil => simp [go,iterateSource,batch]
  | cons b u ih =>
    rw [List.cons_append,List.length_cons,go,iterateSource,pop,List.append_assoc,
      ←go,ih,List.append_assoc,batch,show p+1+u.length=p+(u.length+1) by omega]

def amount (a b : Bool) := 2*a.toNat+b.toNat

theorem one (a b : Bool) (v : Word) :
    go (cfg (phase a) (block a b++v)) (piece b).length=
      cfg (phase (result a b)) (v++hs (amount a b)) := by
  have h := consume (phase a) (block a b) v
  rw [show batch (phase a) (block a b)=hs (amount a b) by
    cases a <;> cases b <;> decide] at h
  cases a <;> cases b <;> exact h

def Form (s : Entry) (a : Bool) (w : Word) :=
  ∃n,s=cfg (phase a) (blocks a w++(trailer (reg a w)++hs n))
def head (w : Word) := w.head?.getD false

variable {s : Entry} {a : Bool} {w : Word}

theorem Form.pair (h : Form s a w) :
    ∃v,s=cfg (phase a) (block a (head w)++v) := by
  obtain ⟨n,rfl⟩ := h
  cases w with
  | cons b w =>
    rw [blocks,List.append_assoc]
    exact ⟨_,rfl⟩
  | nil =>
    cases a
    · exact ⟨block true false++hs n,rfl⟩
    exact ⟨hs n,rfl⟩

theorem Form.next (h : Form s a w) :
    Form (go s (piece (head w)).length) (result a (head w)) w.tail := by
  obtain ⟨n,rfl⟩ := h
  cases w with
  | cons b w =>
    refine ⟨n+amount a b,?_⟩
    rw [blocks,List.append_assoc,show head (b::w)=b by rfl,one,reg,
      List.tail_cons,hsAppend,List.append_assoc,List.append_assoc]
  | nil =>
    cases a
    · refine ⟨n,?_⟩
      have h := one false false (block true false++hs n)
      rw [show hs (amount false false)=[] by rfl,List.append_nil] at h
      exact h
    refine ⟨n+1,?_⟩
    have h := one true false (hs n)
    rw [←hsAppend,show n+amount true false=n+1+1 by
      rw [show amount true false=2 by rfl],hs] at h
    exact h

theorem startForm (w : Word) : Form (go (start w) (begin w)) false w := by
  refine ⟨0,?_⟩
  rw [(written w).1,hs,List.append_nil]
  rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Recur.Tag
