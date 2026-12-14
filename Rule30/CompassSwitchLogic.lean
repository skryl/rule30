import Rule30.CompassSwitchAlarm

/-!
A signed walk with a computed direction change. H records parity
changes. Its new value selects whether to reverse B for the next
step. The direction used this step is always the old B.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Switch

structure State where
  h : Bool
  b : Bool
  y : Int
  deriving DecidableEq, Repr

def State.c (s : State) := decide (s.y%2=1)
def State.d (s : State) := decide (s.y%4≥2)
def State.port (s : State) : Port := ⟨s.c,s.h,s.b,s.d⟩
def State.flip (s : State) := s.h ^^ s.c

def next (s : State) : State :=
  ⟨s.flip,s.b ^^ s.flip,s.y + if s.b then 1 else -1⟩

def stop (s : State) := s.y=0

theorem State.parity (s : State) : (next s).c=(!s.c) := by
  by_cases c : s.y%2=1 <;> cases h : s.b <;>
    simp [State.c,next,c,h] <;> omega

theorem State.second (s : State) : (next s).d=(s.d ^^ (s.b==s.c)) := by
  by_cases c : s.y%2=1 <;> cases h : s.b <;> by_cases d : s.y%4≥2 <;>
    simp [State.d,State.c,next,c,h,d] <;> omega

theorem State.port_next (s : State) : (next s).port=s.port.advance := by
  rw [port,parity,second]
  rfl

theorem State.number (s : State) : (s.port.low:Int)=s.y%4 := by
  by_cases c : s.y%2=1 <;> by_cases d : s.y%4≥2 <;>
    simp [Port.low,State.port,State.d,State.c,c,d] <;> omega

def trend (s : State) := s.b ^^ (s.h && !s.c)

def orient (u : Bool) (z : Int) := if u then z else -z

def rank (s : State) : Int :=
  2*orient (trend s) s.y + if s.h then 3*s.c.toNat else 2-s.c.toNat

def locate (u : Bool) (z : Int) : State :=
  ⟨decide (z%4<2),u ^^ decide (z%4=0),
    orient u (2*(z/4) + if z%4<2 then -(z%2) else z%2)⟩

theorem locate.c (u : Bool) (z : Int) : (locate u z).c=decide (z%2=1) := by
  rw [State.c]
  cases u <;> simp [locate,orient] <;> split <;> omega

theorem locate.trend (u : Bool) (z : Int) : trend (locate u z)=u := by
  rw [Switch.trend,locate.c]
  rcases (show z%4=0 ∨ z%4=1 ∨ z%4=2 ∨ z%4=3 by omega) with h|h|h|h <;>
    cases u <;> by_cases p : z%2=1 <;> simp [locate,h,p] <;> omega

theorem locate.rank (u : Bool) (z : Int) : Switch.rank (locate u z)=z := by
  rw [Switch.rank,locate.trend,locate.c]
  rcases (show z%4=0 ∨ z%4=1 ∨ z%4=2 ∨ z%4=3 by omega) with h|h|h|h <;>
    cases u <;> by_cases p : z%2=1 <;> simp [locate,orient,h,p] <;> omega

theorem locate.exact (s : State) : locate (Switch.trend s) (Switch.rank s)=s := by
  obtain ⟨h,b,y⟩ := s
  by_cases c : y%2=1 <;> cases h <;> cases b <;>
    simp [Switch.rank,Switch.trend,locate,State.c,orient,c] <;>
    repeat' first | split | constructor | omega

theorem trend.next (s : State) : trend (Switch.next s)=trend s := by
  rw [trend,State.parity,trend]
  change ((s.b ^^ (s.h ^^ s.c)) ^^ ((s.h ^^ s.c) && !(!s.c)))=_
  exact (show ∀ c h b : Bool,
    ((b ^^ (h ^^ c)) ^^ ((h ^^ c) && !(!c)))=(b ^^ (h && !c)) by decide) _ _ _

theorem rank.next (s : State) : rank (Switch.next s)=rank s+1 := by
  rw [rank,trend.next,State.parity,rank]
  cases h : s.h <;> cases b : s.b <;> cases c : s.c <;>
    simp [Switch.next,State.flip,trend,orient,h,b,c] <;> omega

theorem stop.iff (s : State) : stop s ↔ rank s=0 ∨ rank s=2 := by
  obtain ⟨h,b,y⟩ := s
  by_cases c : y%2=1 <;> cases h <;> cases b <;>
    simp [stop,rank,trend,State.c,orient,c] <;> omega

theorem locate.next (u : Bool) (z : Int) : Switch.next (locate u z)=locate u (z+1) := by
  have h := locate.exact (Switch.next (locate u z))
  rw [trend.next,rank.next,locate.rank,locate.trend] at h
  exact h.symm

theorem trajectory (s : State) (n : Nat) :
    iterateSource next s n=locate (trend s) (rank s+n) := by
  induction n generalizing s with
  | zero => rw [iterateSource,Int.natCast_zero,Int.add_zero,locate.exact]
  | succ n ih =>
    rw [iterateSource,ih,trend.next,rank.next,show rank s+1+n=rank s+↑(n+1:Nat) by omega]

theorem drift (s : State) (n : Nat) :
    iterateSource next s (4*n)=⟨s.h,s.b,s.y+orient (trend s) (2*n)⟩ := by
  rw [trajectory]
  have q := locate.exact s
  unfold locate at *
  rw [show (rank s+↑(4*n:Nat))%4=rank s%4 by omega,
    show (rank s+↑(4*n:Nat))%2=rank s%2 by omega]
  have e := congrArg State.y q
  rw [← congrArg State.h q,← congrArg State.b q]
  congr 1
  cases t : trend s <;> simp [orient,t] at * <;>
    split <;> omega

theorem reversal (s : State) :
    ∃ i : Nat, i<4 ∧ (iterateSource next s (i+1)).b≠(iterateSource next s i).b := by
  have a : ∃ i : Nat, i<4 ∧ (rank s+i)%4=0 := ⟨(-rank s%4).toNat,by omega⟩
  obtain ⟨i,hi,h⟩ := a
  refine ⟨i,hi,?_⟩
  rw [trajectory,trajectory,locate,locate,show (rank s+↑(i+1:Nat))%4=1 by omega,h]
  cases trend s <;> simp

end Rule30.Rotor.Front.Pair.Compass.Switch
