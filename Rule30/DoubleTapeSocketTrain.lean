import Rule30.DoubleTapeSocketCnot

/-! All four target/control combinations are available on the same
two sites of the geometric board. A choice of either site at load
time leaves every subsequent pulse in place. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Socket
open Ruler
open Direction (Timer rawPair change)
open Transit.Front (Rays sample find)
set_option Elab.async false

def Command (x : Row) (p u v : Bool) (r : Nat → Int) (k n b : Nat) :=
  ∀ i≤n,
    let y := frame x (129280*i)
    let hit := frame y 5911 200
    decode p u v r k i x=(b+i)%2^(k+1) ∧
      Timer y (n-i) p u v ∧ Direction.second (frame y 24)=rawPair u v ∧ hit=decide (i=n) ∧
      Direction.second (frame y 5922)=(rawPair u v+change p hit)%4

def block (k : Nat) := 129280*2^k

variable {p u v : Bool} {r : Nat → Int} {x y : Row} {k n b : Nat}

theorem Generator.commandOf (g : Generator p u v r)
    (e : ∀ i≥r k, x i=board p u v r k n b i) : Command x p u v r k n b := by
  have lt := g.low k
  have ready := (g.timer k n b).copy (y:=x) (fun _ hi => e _ (by omega))
  intro i hi
  have h := ready.remaining hi
  obtain ⟨a,c,d⟩ := h.command
  rw [a] at d
  refine ⟨?_,h,a,c.trans (decide_eq_decide.mpr (by omega)),d⟩
  apply Rays.unique g (Nat.mod_lt _ (Nat.two_pow_pos _))
  intro j hj
  have low : r k≤r j := by
    rcases Nat.eq_or_lt_of_le (show j≤k by omega) with rfl|h
    · omega
    exact Int.le_of_lt (Rays.earlier g h)
  have periodic := Rays.periodic g 0 0 ((b+i)%2^(k+1)) (k+1) ((b+i)/2^(k+1)) j hj
  rw [Nat.mod_add_div] at periodic
  apply periodic.symm.trans
  have eq := (Ruler.same e (129280*i) _ low).trans (g.tap k n b i j hi (by omega))
  simpa [sample,atPhase,digits] using eq.symm

theorem Generator.controlled (g : Generator p u v r)
    (e : Variant y (board p u v r k n b) (r k)) :
    ∃ c, (c=b ∨ c=b+2^k) ∧ ∀ i≥r k, y i=board p u v r k n c i := by
  by_cases eq : y (r k)=board p u v r k n b (r k)
  · refine ⟨b,.inl rfl,?_⟩
    intro i lo
    by_cases same : i=r k
    · rwa [same]
    exact e i (.inr (by omega))
  refine ⟨b+2^k,.inr rfl,?_⟩
  intro i lo
  have f := g.switch k n b
  by_cases same : i=r k
  · rw [same,f.1]
    exact (show ∀ a b : Bool, a≠b → a=(!b) by decide) _ _ eq
  exact (e i (.inr (by omega))).trans (f.2.1 i same).symm

theorem Generator.installed (g : Generator p u v r)
    (e : Variant y (board p u v r k n b) (r k)) :
    Rhythm.Core y (anchor r k) ∧
    (∃ c, (c=b ∨ c=b+2^k) ∧ Command y p u v r k n c) ∧
    Rhythm.Returns y (rightCell 201 (Direction.count n)) := by
  have lt := g.low k
  refine ⟨(g.core k n b).copy (fun _ hi => e _ (.inl (by unfold anchor at hi;omega))),?_,?_⟩
  · obtain ⟨c,hc,high⟩ := g.controlled e
    exact ⟨c,hc,g.commandOf high⟩
  have high (i : Int) (hi : rightCell 201 (Direction.count n)+1≤i) :
      y i=stock 58 i := by
    have top : 201≤i := by unfold rightCell at hi;omega
    rw [e _ (.inr (by omega)),g.high _ _ _ _ (by omega),clear,if_neg (by omega),
      atPhase.high _ _ _ _ _ (by omega),Direction.prepared,
      Ruler.same (Direction.paired.install p false (!p) u v).2.2 _ _ top,DoubleTape.phase]
  intro m i hi
  rw [Ruler.same high _ _ (by omega),high i (by omega),DoubleTape.phase,stock,stock]
  exact Compass.bit.same (by omega)

theorem Generator.train (g : Generator p u v r) (k b : Nat) :
    ∃ δ<block k, ∀ n y, Variant y (board p u v r k n b) (r k) →
      ∀ m, block k*m+δ<129280*n+5910 →
        Cnot (frame y (block k*m+δ)) (r k) ∧
        (block k*(m+1)+δ<129280*n+5910 →
          Pulse y (r k) (block k) (block k*m+δ)) := by
  have h := g.digit b k
  rw [atPhase,Nat.mul_add,Ruler.add] at h
  obtain ⟨δ,lt,live⟩ := recurring (p:=block k) (by unfold block;omega) h
  refine ⟨δ,lt,?_⟩
  intro n y e m hi
  have low := g.low k
  have c := (live m).1
  have fixed (i : Int) (lo : r k<i) (up : i<201) :
      frame y (block k*m+δ) i=frame (atPhase p u v b) (block k*m+δ) i :=
    (e.high _ _ lo).trans (g.trace k n b _ hi _ (by omega) up)
  have a := Cnot.of_clear ((fixed (r k+1) (by omega) (by omega)).trans c.1)
    ((fixed (r k+2) (by omega) (by omega)).trans c.2.1)
  refine ⟨a,fun next => Pulse.variant (x:=board p u v r k n b) ⟨?_,?_⟩ e⟩
  · exact Cnot.of_clear ((g.trace k n b _ hi _ (by omega) (by omega)).trans c.1)
      ((g.trace k n b _ hi _ (by omega) (by omega)).trans c.2.1)
  rw [Nat.mul_succ] at next
  rw [g.trace _ _ _ _ (by omega) _ (by omega) (by omega),
    g.trace _ _ _ _ hi _ (by omega) (by omega)]
  exact (live m).2

theorem Generator.program (g : Generator p u v r) (k b : Nat) :
    ∃ δ<block k, ∀ n m, block k*m+δ<129280*n+5910 → ∀ A B : Bool,
      ∃ y, Variant y (board p u v r k n b) (r k) ∧
        Rhythm.Core y (anchor r k) ∧
        (∃ c, (c=b ∨ c=b+2^k) ∧ Command y p u v r k n c) ∧
        let z := frame y (block k*m+δ)
        z (r k-1)=A ∧ z (r k)=B ∧ frame z 1 (r k-1)=(A ^^ B) ∧ frame z 1 (r k)=B ∧
        ∀ l, block k*l+δ<129280*n+5910 → Cnot (frame y (block k*l+δ)) (r k) := by
  obtain ⟨δ,lt,h⟩ := g.train k b
  refine ⟨δ,lt,?_⟩
  intro n m hi A B
  obtain ⟨y,e,a,c⟩ := Socket.program (board p u v r k n b) (r k) (block k*m+δ) A B
  obtain ⟨live,cmd,_⟩ := g.installed e
  obtain ⟨_,_,f,d⟩ := (h n y e m hi).1
  rw [a,c] at f
  exact ⟨y,e,live,cmd,a,c,f,d.trans c,fun l hl => (h n y e l hl).1⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Socket
