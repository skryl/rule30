import Rule30.CompassFourCounter

/-!
Read the high counter directly from its storage rays on one row.
The decoder takes a precision and the current physical snapshot.
No clock, original input or elapsed time is supplied. Reading in
this theorem is external. The low controller has a separate
physical feedback path from the actual parity bit.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Four.Counter
open Ruler
open Memory (snapshot ray)

def tap (i : Nat) := ray key start i

def observe (z : Row) (w : Nat) : Fin 4 × Nat :=
  let s := read z
  (horizontal s,4*Memory.high key start z (phase s) w+low s)

private theorem residue (q r w : Nat) (h : r<4) :
    (4*q+r)%(4*2^w)=4*(q%2^w)+r := by
  have e : 4*q+r=4*(q%2^w)+r+4*2^w*(q/2^w) := by
    have a := Nat.mod_add_div q (2^w)
    rw [Nat.mul_assoc 4 (2^w)]
    omega
  have lt := Nat.mod_lt q (Nat.two_pow_pos w)
  rw [e,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]

theorem install.observe (p : Registers) (w : Nat) :
    Counter.observe (install p) w=(p.x,p.y%(4*2^w)) := by
  obtain ⟨e,h⟩ := raw.y p
  simp only [Counter.observe,(install.ready p).bits,raw.x,e,residue _ _ w h]
  rw [install,splitRank,Memory.decode]

/-- Every return contains all requested digits, even if the
requested precision is first chosen after the return. -/
theorem recover (p : Registers) (n w : Nat) :
    observe (frame (install p) (512*n)) w=
      ((states p n).x,(states p n).y%(4*2^w)) := by
  rw [forever,install.observe]

theorem observe.locality {z z' : Row} (w : Nat) (h : read z=read z')
    (e : ∀ i<w, z (tap i)=z' (tap i)) :
    observe z w=observe z' w := by
  simp only [observe,h,Memory.high.locality key start _ w e]

theorem rank.states (p : Registers) (n : Nat) : rank (states p n)=rank p+n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Counter.states,rank.next,ih];rfl

theorem rank.inj {p q : Registers} (h : rank p=rank q) : p=q := by
  rcases p with ⟨x,b,m⟩
  rcases q with ⟨y,c,n⟩
  have lt (z : Fin 4) (d : Bool) : place z d<8 := by decide +revert +kernel
  have a := lt x b
  have g := lt y c
  change 8*m+place x b=8*n+place y c at h
  have e (x y : Fin 4) (b c : Bool) : place x b=place y c → x=y ∧ b=c := by
    decide +revert +kernel
  obtain ⟨rfl,rfl⟩ := e x y b c (by omega)
  rw [show m=n by omega]

theorem initial : install (input 1 0)=seed key start := by
  rw [install,snapshot,show rank (input 1 0)=0 by decide,Nat.mul_zero,origin]

/-- One orbit visits every pair of finite X and unbounded Y. -/
theorem visits (p : Registers) : states (input 1 0) (rank p)=p := by
  apply rank.inj
  rw [rank.states,show rank (input 1 0)=0 by decide,Nat.zero_add]

theorem eight (p : Registers) (m : Nat) :
    states p (8*m)={ p with high := p.high+m } := by
  apply rank.inj
  rw [rank.states]
  simp only [rank,Nat.mul_add]
  omega

theorem growth (p : Registers) (m : Nat) : (states p (8*m)).y=p.y+2*m := by
  rw [eight]
  simp only [Registers.y]
  omega

theorem sameLow (p : Registers) (m : Nat) :
    read (install {p with high := p.high+2*m})=read (install p) := by
  rw [(install.ready _).bits,(install.ready _).bits]
  simp only [Registers.raw,show (p.high+2*m)%2=p.high%2 by omega]

/-- Two valid counter values whose first distinction is arbitrarily
far to the left. Every ray strictly to its right agrees forever. -/
theorem separate (p : Registers) (i : Nat) (t : Nat) :
    let q := {p with high := p.high+2*2^i}
    Rightmost (frame (install q) t) (frame (install p) t) (tap i) := by
  dsimp only
  apply front
  let m := p.high/2
  let r := phase p.raw
  have lo : rank p=16*m+r := splitRank _
  have hi : rank {p with high := p.high+2*2^i}=16*(m+2^i)+r := by
    rw [rank]
    simp only
    unfold rank at lo
    omega
  rw [install,install,lo,hi]
  constructor
  · rw [tap,(Memory.carry key start m r i).1]
    simp
  intro j hj
  by_cases pos : 0≤j
  · have good (n : Nat) : Ready (snapshot key start (16*n+r)) key (orbit key start r) := by
      rw [snapshot,Nat.mul_add,add]
      exact (snapshot.ready key start n).forever r
    have h := (good (m+2^i) j.toNat).trans (good m j.toNat).symm
    rwa [Int.toNat_of_nonneg pos] at h
  let c := Memory.clock key start
  have d : (-1-j).toNat<c.tap i := by
    change -1-(c.tap i:Int)<j at hj
    omega
  have w := c.same (Memory.pass.lawful key start r) m i _ d
  have eq (n : Nat) :
      Memory.pass key start r (c.state n) (-1-j).toNat=snapshot key start (16*n+r) j := by
    have z := congrFun (snapshot.after key start n r) (-1-j).toNat
    rw [← Memory.returns,Memory.memory,show -1-(↑(-1-j).toNat:Int)=j by omega] at z
    simpa only [c,Odometer.Clock.state,Memory.clock] using z.symm
  rw [eq,eq] at w
  exact w

/-- The complete finite-width controller trace cannot test Y=0.
The positive comparison is another ordinary autonomous input. -/
theorem no_local_zero (x : Fin 4) (i t : Nat) :
    let off := install (input x 0)
    let on := install (input x (4*2^i))
    frame on t (tap i)≠frame off t (tap i) ∧
      ∀ j≥ -(i:Int), frame on t j=frame off t j := by
  have e : input x (4*2^i)={ input x 0 with high := (input x 0).high+2*2^i } := by
    simp [input,show 4*2^i%2=0 by omega,show 4*2^i/2=2*2^i by omega]
  have u := separate (input x 0) i t
  dsimp only
  rw [e]
  refine ⟨u.1,fun j hj => u.2 j ?_⟩
  have h := (Memory.fresh key start i).2.1
  unfold tap
  omega

end Rule30.Rotor.Front.Pair.Compass.Four.Counter
