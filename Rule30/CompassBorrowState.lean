import Rule30.CompassBorrowAlarm

/-!
The first register counts down cyclically. Its zero test decides
when to decrement the independent, signed second register.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Borrow

structure State where
  a : Fin 4
  b : Int
  deriving DecidableEq, Repr

def down (a : Fin 4) : Fin 4 := ⟨(a.val+3)%4,by omega⟩
def next (s : State) : State := ⟨down s.a,s.b-(if s.a=0 then 1 else 0)⟩
def stop (s : State) := s.a=0 ∧ s.b=0

def State.p (s : State) := decide (s.b%2=1)
def State.q (s : State) := decide (s.b%4≥2)
def port (a : Fin 4) (p : Bool) : Port :=
  ⟨a.val.testBit 0,a.val.testBit 1,p⟩
def State.port (s : State) := Borrow.port s.a s.p

theorem State.zero (s : State) : s.port.zero=decide (s.a=0) :=
  (show ∀ a p, (Borrow.port a p).zero=decide (a=0) by decide +kernel) s.a s.p

theorem State.low (s : State) : s.port.a=s.a.val :=
  (show ∀ a p, (Borrow.port a p).a=a.val by decide +kernel) s.a s.p

theorem State.parity (s : State) : (next s).p=(s.p ^^ s.port.zero) := by
  rw [s.zero]
  by_cases l : s.a=0 <;> by_cases h : s.b%2=1 <;>
    simp [p,next,l,h] <;> omega

theorem State.second (s : State) :
    (next s).q=(s.q ^^ (s.port.zero && !s.p)) := by
  rw [s.zero]
  by_cases a : s.a=0 <;> by_cases b : s.b%2=1 <;> by_cases c : 2≤s.b%4 <;>
    simp [q,p,next,a,b,c] <;> omega

theorem State.advance (s : State) : (next s).port=s.port.next := by
  rw [State.port,parity]
  exact (show ∀ a p, Borrow.port (down a) (p ^^ (Borrow.port a p).zero)=
    (Borrow.port a p).next by decide +kernel) s.a s.p

theorem State.raw (s : State) : (s.p.toNat:Int)+2*s.q.toNat=s.b%4 := by
  by_cases a : s.b%2=1 <;> by_cases b : 2≤s.b%4 <;> simp [p,q,a,b] <;> omega

def rank (s : State) := -4*s.b-s.a.val
def locate (z : Int) : State := ⟨⟨((-z)%4).toNat,by omega⟩,(-z)/4⟩

theorem rank.next (s : State) : rank (Borrow.next s)=rank s+1 := by
  unfold rank Borrow.next down
  dsimp
  split <;> omega

theorem locate.rank (z : Int) : Borrow.rank (locate z)=z := by
  unfold Borrow.rank locate
  dsimp
  omega

theorem locate.exact (s : State) : locate (Borrow.rank s)=s := by
  obtain ⟨a,b⟩ := s
  unfold locate Borrow.rank
  dsimp
  congr 1
  · apply Fin.ext
    dsimp
    omega
  omega

theorem locate.next (z : Int) : Borrow.next (locate z)=locate (z+1) := by
  have h := locate.exact (Borrow.next (locate z))
  rw [rank.next,locate.rank] at h
  exact h.symm

theorem stop.iff (s : State) : stop s ↔ rank s=0 := by
  unfold stop rank
  omega

theorem trajectory (s : State) (n : Nat) :
    iterateSource next s n=locate (rank s+n) := by
  induction n generalizing s with
  | zero => rw [iterateSource,Int.natCast_zero,Int.add_zero,locate.exact]
  | succ n ih =>
    rw [iterateSource,ih,rank.next,show rank s+1+n=rank s+↑(n+1:Nat) by omega]

theorem every_four (s : State) (n : Nat) :
    iterateSource next s (4*n)=⟨s.a,s.b-n⟩ := by
  rw [trajectory,show rank s+↑(4*n:Nat)=rank ⟨s.a,s.b-n⟩ by unfold rank;dsimp;omega,
    locate.exact]

theorem when (s : State) (n : Nat) :
    (iterateSource next s n).a=0 ↔ n%4=s.a.val := by
  rw [trajectory,locate]
  unfold rank
  simp only [Fin.ext_iff]
  dsimp
  omega

end Rule30.Rotor.Front.Pair.Compass.Borrow
