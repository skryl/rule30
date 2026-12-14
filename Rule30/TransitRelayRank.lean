import Rule30.TransitRelayMerge

/-!
Three raw input bits and an arbitrary natural number. Every
round evaluates a binary gate into the target. The result is
both a control and an input to the following round. An integer
rank describes the resulting restricted computation exactly.
-/
namespace Rule30.Transit.Relay

def Bits.phase (d : Bits) := d.u.toNat+2*(d.u ^^ d.v).toNat
def Bits.slot (d : Bits) := d.phase+4*d.t.toNat
def Bits.go (d : Bits) := d.active && d.t

structure State where
  bits : Bits
  high : Nat
  deriving DecidableEq, Repr

def State.out (s : State) (g : Gate) := s.bits.mix g
def State.next (s : State) (g : Gate) : State :=
  ⟨s.bits.next g,s.high+(s.out g).go.toNat⟩

def State.rank (s : State) (g : Gate) := (s.out g).slot+8*s.high
def State.iter (s : State) (g : Gate) : Nat → State
  | 0 => s
  | k+1 => (s.iter g k).next g

def origin (g : Gate) : State := ⟨(Bits.mk false false false).mix g,0⟩

theorem Bits.small (d : Bits) : d.slot<8 := by
  obtain ⟨u,v,t⟩ := d
  decide +revert +kernel

theorem Bits.unique (d e : Bits) : d.slot=e.slot → d=e := by
  obtain ⟨u,v,t⟩ := d
  obtain ⟨a,b,c⟩ := e
  decide +revert +kernel

theorem Bits.step (d : Bits) : d.turn.slot+8*d.go.toNat=d.slot+1 := by
  obtain ⟨u,v,t⟩ := d
  decide +revert +kernel

theorem origin.rank (g : Gate) : (origin g).rank g=0 := by
  simp only [origin,State.rank,State.out,Bits.cancel]
  rfl

namespace State
variable (s : State) (g : Gate)

theorem out_next : (s.next g).out g=(s.out g).turn := Bits.follow ..

theorem rank_next : (s.next g).rank g=s.rank g+1 := by
  have a := (s.out g).step
  rw [rank,out_next,rank]
  change (s.out g).turn.slot+8*(s.high+(s.out g).go.toNat)=_
  omega

theorem rank_iter (k : Nat) : (s.iter g k).rank g=s.rank g+k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iter,rank_next,ih,Nat.add_assoc]

theorem same (t : State) (h : s.rank g=t.rank g) : s=t := by
  have a := (s.out g).small
  have b := (t.out g).small
  unfold rank at h
  have e := (s.out g).unique (t.out g) (by omega)
  have f : s.high=t.high := by omega
  have u : s.bits=t.bits := by
    rw [← Bits.cancel g s.bits,← Bits.cancel g t.bits]
    exact congrArg (fun d => d.mix g) e
  exact (show s=⟨s.bits,s.high⟩ from rfl).trans (by rw [u,f])

theorem appears : (origin g).iter g (s.rank g)=s := by
  apply State.same _ g
  rw [rank_iter,origin.rank,Nat.zero_add]

theorem cycle (m : Nat) : s.iter g (8*m)=⟨s.bits,s.high+m⟩ := by
  apply State.same _ g
  rw [rank_iter,rank,rank]
  change (s.out g).slot+8*s.high+8*m=(s.out g).slot+8*(s.high+m)
  omega

theorem quotient : s.rank g/8=s.high := by
  have := (s.out g).small
  unfold rank
  omega

theorem remainder : s.rank g%8=(s.out g).slot := by
  rw [rank,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (s.out g).small]

end State
end Rule30.Transit.Relay
