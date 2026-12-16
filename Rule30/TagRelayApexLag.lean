import Rule30.TagRelayApexEcho

/-! A repeating command stream supplies its own comparison trace. Two readings on one column can isolate a phase change without an external clock or a separate reference row. -/
namespace Rule30.TagRelay.Apex
open HiddenTile.Holly.Home.Sixteen (Nibble Ready)

namespace Echo
open Stream (Program clock state)

variable {p : Program} {m : Nat} {x : Row} {i : Nibble}

def Repeats (p : Program) (m : Nat) := ∀n,p (m+n)=p n

private theorem Repeats.take (h : Repeats p m) (i n : Nat) :
    Stream.take p (m+i) n=Stream.take p i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => rw [Stream.take,Stream.take,h i,Nat.add_assoc,ih]

theorem Repeats.tape (h : Repeats p m) : Stream.tape p m=Stream.tape p 0 := by
  funext j
  rw [Stream.tape,Stream.tape]
  split
  · rw [Stream.prefixRow,Stream.prefixRow,show Stream.take p m (-j).toNat=Stream.take p 0 (-j).toNat
       from h.take 0 _]
  rfl

theorem Repeats.state_eq (h : Repeats p m) (i : Nibble) (n : Nat) :
    state p i (m+n)=state p (state p i m) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.add_succ,Stream.state,h n,ih]
    rfl

theorem Repeats.ready (h : Repeats p m) (g : Ready x (Stream.tape p 0) i) :
    Ready (run x (clock p m)) (Stream.tape p 0) (state p i m) := by
  have e := Stream.resume g m
  rwa [h.tape] at e

/-- Look at a single site twice, a whole program period apart. -/
def pair (x : Row) (d t : Nat) := (run x t sensor,run x (d+t) sensor)

theorem Repeats.pair_iff (h : Repeats p m) (ok : ∀j,Audible (p j))
    (g : Ready x (Stream.tape p 0) i) (t : Nat) (b : Bool) :
    pair x (clock p m) t=(b,!b) ↔
      ∃n,t=sample p n ∧ decide (state p i n=5)=b ∧ decide (state p i (m+n)=5)=(!b) := by
  have u := h.ready g
  rw [pair,run_add]
  constructor
  · intro e
    have ne : run x t sensor≠run (run x (clock p m)) t sensor := by
      have p := congrArg Prod.fst e
      have q := congrArg Prod.snd e
      simp only at p q
      rw [p,q]
      cases b <;> decide
    obtain ⟨n,rfl,_⟩ := (trace ok g u t).mp ne
    rw [mark ok g,mark ok u,←h.state_eq,Prod.mk.injEq] at e
    exact ⟨n,rfl,e⟩
  rintro ⟨n,rfl,r,s⟩
  rw [mark ok g,mark ok u,←h.state_eq,r,s]

end Echo


end Rule30.TagRelay.Apex
