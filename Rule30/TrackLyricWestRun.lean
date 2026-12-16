import Rule30.TrackLyricWestSurvey

/-! A running controller follows the actual sequence of Queue launch
indices. It neither enumerates trial words nor encodes the input in
the initial register. Every live step visits the first nonzero pair;
the sole accepting transition reads an actual cell equal to one. -/
namespace Rule30.TrackLyric.West.Slots
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
open DoubleRelay.Bobbin.Track
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 1050

def running (p : CTS.Program) (w : Word) (k : Nat) :=
  ∃t,opening p w k t ∧ Empty.expanded p w k ∧ k≤t/period p ∧
    start p (trace p w) (t/period p) true

def reports (p : CTS.Program) (x : Row) := ∃t,rings p (signal p x) t

variable {p : CTS.Program} {w v : Word} {k t : Nat} {a : Bool}

theorem duration (o : opening p w k t) (g : Empty.expanded p w k) (z : w≠[])
    (e : line p w k=a::v) :
    increment p (t/period p) true a=(t+period p*Queue.cost p (3*k) a v)/period p := by
  rw [increment,Digits.decoded (measured o).2,Nat.add_mul_div_left _ _ (positive p)]
  rw [(Empty.genuine o g z).1,e,Queue.cost,Queue.limit,
    show 3*k+3+3*v.length=3*(k+(a::v).length) by simp;omega,Nat.pow_mul,Nat.add_assoc]
  rfl

theorem step (r : running p w k) (z : w≠[]) (e : line p w k=a::v) :
    running p w (k+1) := by
  obtain ⟨t,o,g,i,b⟩ := r
  have u := Clock.advance o e
  have l : t/period p<(t+period p*Queue.cost p (3*k) a v)/period p := by
    rw [Nat.add_mul_div_left _ _ (positive p)]
    exact Nat.lt_add_of_pos_right (Queue.crossed ..).1
  exact ⟨_,u,Nat.lt_of_lt_of_le g (lengthNext ..),Nat.lt_of_le_of_lt i l,
    cross (by rw [←e];exact (measured o).2) b (duration o g z e) l
      ⟨_,_,(measured u).2⟩⟩

theorem begins (P v : Word) : running (Shape.table P) (true::v) 1 := by
  obtain ⟨o,g⟩ := Clock.start P v
  refine ⟨_,o,g,?_,primed P v⟩
  rw [Clock.boot,Nat.mul_div_cancel_left _ (positive _)]
  exact Nat.le_add_right _ _

theorem onwardFrom (z : w≠[]) (x : running p w 1) (k : Nat) :
    (Halts CTS.next CTS.halted (CTS.initial p w) ∧ reports p ((Queue.code p).row w)) ∨
      running p w (k+1) := by
  induction k with
  | zero => exact .inr x
  | succ k ih =>
    rcases ih with b|r
    · exact .inl b
    cases e : line p w (k+1) with
    | nil =>
      obtain ⟨t,o,_,_,a⟩ := r
      have y := (measured o).2
      rw [e] at y
      exact .inl ⟨⟨k+1,e⟩,done y a⟩
    | cons b u => exact .inr (step r z e)

theorem fromFirst (z : w≠[]) (x : running p w 1) :
    reports p ((Queue.code p).row w) ↔ Halts CTS.next CTS.halted (CTS.initial p w) := by
  constructor
  · rintro ⟨t,g⟩
    rcases onwardFrom z x t with b | ⟨s,o,_,d,r⟩
    · exact b.1
    have := bound r g
    omega
  rintro ⟨k,b⟩
  rcases onwardFrom z x k with a | ⟨s,o,_,_,r⟩
  · exact a.2
  have e : line p w (k+1)=[] :=
    Classical.byContradiction fun y => Nat.not_lt_of_le (Nat.le_succ k) (Empty.beforeEnd y b)
  have h := (measured o).2
  rw [e] at h
  exact done h r

theorem progress (P v : Word) (k : Nat) :
    let p := Shape.table P
    let w := true::v
    (Halts CTS.next CTS.halted (CTS.initial p w) ∧ reports p ((Queue.code p).row w)) ∨
      running p w (k+1) := by
  exact onwardFrom (by simp) (begins P v) k

theorem universal (P w : Word) (l : ∃v,w=true::v) :
    let p := Shape.table P
    reports p ((Queue.code p).row w) ↔ Halts CTS.next CTS.halted (CTS.initial p w) := by
  obtain ⟨v,rfl⟩ := l
  exact fromFirst (by simp) (begins P v)

end Rule30.TrackLyric.West.Slots
