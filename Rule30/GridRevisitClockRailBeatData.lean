import Rule30.GridRevisitClockRailBeatStation

/-!
A second fixed column carries data at the first 101. Borrows invert
the marker. The invariant is marker XOR the low bit of the number
of full pulses. It survives changes of station as well as decrements.
-/
namespace Rule30.Grid.Revisit.ClockRail.Beat
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Race Growth
open Shadow.Control
open Counter (Window)
open LampStop.Quint
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8200

variable {x : Tape} {n i k t : Nat} {r : Digit.D} {b : Bool}

def data (i : Nat) (b : Bool) := b ^^ (i%2==1)

theorem raw (hn : 2≤n) (h : Digit.Ready x n 0 0 b) :
    steps x 4 (n-1)=b := by
  have e : phaseWord 0 b=digits "2122" ++ (if b then hot else warm) ::
      (phaseWord 0 b).drop 5 := by cases b <;> rfl
  have z := zeroWord h
  rw [e] at z
  have q := (future_cons.mp (Trigger.split z).2).1
  rw [show (digits "2122").length=4 by rfl] at q
  have a := forward_tick x (n-1) 4
  rw [show n-1+1=n by omega,q] at a
  exact a.symm.trans (by cases b <;> rfl)

theorem preserved (l : 0<5*i+r.val) :
    data (i-(r==0).toNat) (Digit.beat r b)=data i b := by
  by_cases q : r=0
  · subst r
    have e : 0<i := by simp at l;omega
    have v : ((i-1)%2==1)=(!(i%2==1)) := by
      apply Bool.eq_iff_iff.mpr;simp;omega
    simp only [Digit.beat,beq_self_eq_true,Bool.toNat_true,data,v]
    cases b <;> cases (i%2==1) <;> rfl
  simp [Digit.beat,beq_eq_false_iff_ne.mpr q]

theorem readHere (hn : 2≤n) (h : Digit.Ready x n i r b) (u : drop x n=stock)
    (e : k=5*i+r.val) : steps x (12*k+4) (n+12*k-1)=data i b := by
  induction k generalizing x n i r b with
  | zero =>
    have a : i=0 := by omega
    have g : r=0 := Fin.ext (by change r.val=0;omega)
    subst i r
    simp only [Nat.mul_zero,Nat.add_zero,Nat.zero_add,raw hn h]
    simp [data]
  | succ k ih =>
    obtain ⟨v,g⟩ := Digit.down hn h (u.trans supply) (by omega)
    rw [show 12*(k+1)+4=12+(12*k+4) by omega,
      show n+12*(k+1)=n+12+12*k by omega,steps_add,←preserved (r:=r) (by omega)]
    apply ih (by omega) v g
    by_cases q : r=0
    · subst r; simp [Digit.prev] at *;omega
    have f : r.val≠0 := fun e => q (Fin.ext e)
    simp [beq_eq_false_iff_ne.mpr q,Digit.prev];omega

theorem readFar (hn : 2≤n) (h : Digit.Ready x n i r b) (u : drop x n=stock)
    (e : k=5*i+r.val) (m : Nat) :
    steps x (12*(k+15*m)+4) (n+60*m+12*(k+15*m)-1)=data i b := by
  induction m generalizing n i x b k with
  | zero => simp only [Nat.mul_zero,Nat.add_zero];exact readHere hn h u e
  | succ m ih =>
    obtain ⟨z,q⟩ := extend hn h u
    rw [show n+60*(m+1)=n+60+60*m by omega,show k+15*(m+1)=k+15+15*m by omega,
      ih (by omega) z q (by omega)]
    have a : ((i+3)%2==1)=(!(i%2==1)) := by
      apply Bool.eq_iff_iff.mpr;simp;omega
    unfold data
    rw [a]
    cases b <;> cases (i%2==1) <;> rfl

variable {y : Row} {s d m : Nat}

theorem Station.dataAt (h : Station y s n d m k)
    (g : ∀j, Digit.Ready (steps (snapshot y (s+j)) d) (j+n) i r b)
    (e : k=5*i+r.val) :
    Rule30.run y (due d m k) 4=data i b := by
  let j := 2*due d m k+1
  have q := h.launch j
  have a := h.align
  have z := readFar q.pos (g j) q.feed e m
  rw [←steps_add,←Nat.add_assoc d,view _ _ _ _ (by unfold j due;omega),
    show (↑(s+j:Nat)+↑(d+12*(k+15*m)+4:Nat)-
      ↑(j+n+60*m+12*(k+15*m)-1:Nat):Int)=4 by omega] at z
  exact z

end Rule30.Grid.Revisit.ClockRail.Beat
