import Rule30.DoubleTapeSocketBoard

/-! The selected tap and all earlier taps run as a single incrementing
register through the independently chosen geometric zero. Its phase is
uniquely recoverable from the actual cells at each common checkpoint. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Socket
open Ruler
open Direction (Timer prepared rawPair change)
open Transit.Front (Rays sample find)
set_option Elab.async false

def digits (x : Row) (r : Nat → Int) (i : Nat) : Arithmetic.Tape :=
  fun d => frame x (129280*i) (r d)

def decode (p u v : Bool) (r : Nat → Int) (k i : Nat) (x : Row) :=
  find (reference p u v) 129280 r 0 0 (digits x r i) (k+1)

variable {p u v : Bool} {r : Nat → Int}

theorem Generator.trace (g : Generator p u v r) (k n b t : Nat)
    (ht : t<129280*n+5910) (j : Int) (lo : r k≤j) (hi : j<201) :
    frame (board p u v r k n b) t j=frame (atPhase p u v b) t j := by
  let z := Rhythm.mount (source p u v r k b) (anchor r k)
  have high (i : Int) (h : r k≤i) : z i=atPhase p u v b i := by
    rw [show z i=source p u v r k b i from Rhythm.mount.high _ _ _ (by unfold anchor;omega),
      source,if_neg (by omega)]
  have e (i : Int) (h : -1≤i) : shift z 201 i=shift (prepared p u v) 201 i := by
    have lt := g.low k
    rw [shift,shift,high _ (by omega),atPhase.high _ _ _ _ _ (by omega)]
  have edge := prepared.edge p u v
  have q : Rightmost (shift z 201) (stock 820) (-1) :=
    ⟨by rw [e _ (by decide)];exact edge.1,
      fun i h => (e i (by omega)).trans (edge.2 i h)⟩
  have eq (i : Int) (h : i<201) : board p u v r k n b i=z i :=
    if_neg (by unfold rightCell;omega)
  exact ((g.timer k n b).1.sameLower q eq t (by unfold Direction.count;omega) j hi).trans
    (Ruler.same high t j lo)

theorem Generator.tap (g : Generator p u v r) (k n b i d : Nat)
    (hi : i≤n) (hd : d≤k) :
    digits (board p u v r k n b) r i d=atPhase p u v (b+i) (r d) := by
  have low : r k≤r d := by
    rcases Nat.eq_or_lt_of_le hd with rfl|h
    · omega
    exact Int.le_of_lt (Rays.earlier g h)
  have lt := g.low d
  rw [digits,g.trace _ _ _ _ (by omega) _ low (by omega),atPhase,atPhase,
    Nat.mul_add,Ruler.add]

theorem Generator.decoded (g : Generator p u v r) (k n b i : Nat) (hi : i≤n) :
    decode p u v r k i (board p u v r k n b)=(b+i)%2^(k+1) := by
  apply Rays.unique g (Nat.mod_lt _ (Nat.two_pow_pos _))
  intro d hd
  have periodic := Rays.periodic g 0 0 ((b+i)%2^(k+1)) (k+1) ((b+i)/2^(k+1)) d hd
  rw [Nat.mod_add_div] at periodic
  apply periodic.symm.trans
  simpa [sample,atPhase] using (g.tap k n b i d hi (by omega)).symm

theorem Generator.load (g : Generator p u v r) (k n : Nat) (w : Arithmetic.Tape) :
    ∃ b<2^(k+1), Arithmetic.Agree (k+1) (digits (board p u v r k n b) r 0) w := by
  let b := find (reference p u v) 129280 r 0 0 w (k+1)
  obtain ⟨lt,eq⟩ := Rays.finds g 0 0 (k+1) w
  refine ⟨b,lt,fun d hd => ?_⟩
  rw [g.tap _ _ _ _ _ (by omega) (by omega)]
  simpa [b,sample,atPhase] using eq d hd

theorem Generator.command (g : Generator p u v r) (k n b i : Nat) (hi : i≤n) :
    let x := board p u v r k n b
    let y := frame x (129280*i)
    let hit := frame y 5911 200
    decode p u v r k i x=(b+i)%2^(k+1) ∧
      Timer y (n-i) p u v ∧ Direction.second (frame y 24)=rawPair u v ∧ hit=decide (i=n) ∧
      Direction.second (frame y 5922)=(rawPair u v+change p hit)%4 := by
  have f := (g.timer k n b).remaining hi
  obtain ⟨a,c,d⟩ := f.command
  rw [a] at d
  exact ⟨g.decoded k n b i hi,f,a,c.trans (decide_eq_decide.mpr (by omega)),d⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Socket
