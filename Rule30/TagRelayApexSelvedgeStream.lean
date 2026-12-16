import Rule30.TagRelayApexSelvedgeStock

/-!
A finite prefix carries the same physical phases and complete
program turns as its infinite stream. The terminal visit reads the
state after the last command on the stationary register.
-/
namespace Rule30.TagRelay.Apex.Selvedge
open HiddenTile.Holly.Home.Sixteen (Nibble Ready place)
set_option Elab.async false

def batch (p : Stream.Program) (n : Nat) := Stream.take p 0 n
def panel (p : Stream.Program) (n : Nat) (i : Nibble) := board (batch p n) i

variable {x : Row} {i : Nibble} {p : Stream.Program} {k n : Nat}

theorem cost (p : Stream.Program) (n : Nat) : Sequence.size (batch p n)=Stream.clock p n :=
  (Stream.clock_eq p n).symm

theorem state (p : Stream.Program) (i : Nibble) (n : Nat) :
    Sequence.eval (batch p n) i=Stream.state p i n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [batch,Stream.take_add,Sequence.eval_append,←batch,ih,Stream.state]
    simp [Stream.take,Sequence.eval]

theorem Installed.prefixTurn (g : Installed x (batch p n) i) (l : k≤n) :
    Ready (run x (Stream.clock p k)) (Stream.prefixRow p k (n-k) (finish (adjust (batch p n))))
      (Stream.state p i k) := by
  have e : batch p n=batch p k++Stream.take p k (n-k) := by
    have h := Stream.take_add p 0 k (n-k)
    rwa [Nat.add_sub_of_le l,Nat.zero_add] at h
  unfold Installed supplyRow at g
  rw [e,Sequence.lay_append] at g
  rw [←cost,←state,e]
  exact Sequence.send (cs:=batch p k) g

theorem Installed.active (g : Installed x (batch p n) i) (l : k<n) :
    ∃y,Ready (run x (Stream.clock p k)) ((p k).tape y) (Stream.state p i k) := by
  have a := g.prefixTurn (Nat.le_of_lt l)
  rw [show n-k=n-(k+1)+1 by omega] at a
  exact ⟨Stream.prefixRow p (k+1) (n-(k+1)) (finish (adjust (batch p n))),a⟩

theorem Installed.read (g : Installed x (batch p n) i) :
    Ready (run x (Stream.clock p n)) (finish (clocks (Stream.clock p n)))
      (Stream.state p i n) := by
  have a := g.final
  rwa [cost,state] at a

theorem same (p : Stream.Program) (n : Nat) (i : Nibble) (j : Int)
    (l : -↑(Stream.clock p n)≤j) : panel p n i j=Stream.input p i j := by
  unfold panel board Stream.input place
  split
  · rename_i u
    rw [Stream.stencil p 0 n (finish (adjust (batch p n))) j u
      (by rw [Stream.clock_eq] at l;omega)]
    rfl
  rfl

theorem cone (p : Stream.Program) (n : Nat) (i : Nibble) (t : Nat) (j : Int)
    (l : -↑(Stream.clock p n)≤j-↑t) :
    run (panel p n i) t j=run (Stream.input p i) t j := by
  apply light_cone
  exact fun k h _ => same p n i k (by omega)

theorem column (p : Stream.Program) (n : Nat) (i : Nibble) (t : Nat)
    (l : t+884≤Stream.clock p n) :
    run (panel p n i) t sensor=run (Stream.input p i) t sensor :=
  cone _ _ _ _ _ (by unfold sensor;omega)

end Rule30.TagRelay.Apex.Selvedge
