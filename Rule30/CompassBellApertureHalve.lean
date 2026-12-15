import Rule30.CompassBellApertureDigits

/-!
The queue U^m D U^n E compares the binary digits of two unary
counts, least significant first. Equal parities produce the
corresponding queue with both counts halved. Unequal parities mark
at the last bit of the end triple. The zero case circulates forever.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Aperture.Digits

def copies (u : Bits) : Nat → Bits
  | 0 => []
  | n+1 => u++copies u n

theorem combine (u : Bits) (m n : Nat) : copies u (m+n)=copies u m++copies u n := by
  induction m with
  | zero => simp [copies]
  | succ m ih => rw [Nat.succ_add,copies,ih,copies,List.append_assoc]

theorem size (u : Bits) (m : Nat) : (copies u m).length=u.length*m := by
  induction m with
  | zero => simp [copies]
  | succ m ih => rw [copies,List.length_append,ih,Nat.mul_succ,Nat.add_comm]

theorem each {u v : Bits} {i : Fin 6} (p : Reads i u i v) (n : Nat) :
    Reads i (copies u n) i (copies v n) := by
  induction n with
  | zero => exact empty _
  | succ n ih => exact p.join ih

def units := copies unit
def front (m n : Nat) := (units m++gap)++units n
def queue (m n : Nat) := front m n++stop
def round (m n : Nat) := start (queue m n)
def span (m n : Nat) := 3*(m+n+2)

theorem length (m n : Nat) : (queue m n).length=span m n := by
  simp only [queue,front,units,List.length_append,size,
    show unit.length=3 from rfl,show gap.length=3 from rfl,show stop.length=3 from rfl,span]
  omega

private theorem twice (m : Nat) : units (2*m)=copies (unit++unit) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Nat.mul_succ,Nat.add_comm,units,combine]
    change (unit++(unit++[]))++units (2*m)=(unit++unit)++copies (unit++unit) m
    rw [ih,List.append_nil]

private theorem extra (m : Nat) : units (2*m+1)=units (2*m)++data true := by
  rw [units,combine]
  rfl

private theorem left (m : Nat) : Reads 0 (units (2*m)) 0 (units m) := by
  rw [twice]
  exact each ((first true).join (other true)) m

private theorem right (m : Nat) : Reads 3 (units (2*m)) 3 (units m) := by
  rw [twice]
  exact each ((other true).join (first true)) m

private theorem even (m : Nat) : Reads 0 (units (2*m)++gap) 3 (units m++gap) :=
  (left m).join sepLeft

private theorem odd (m : Nat) : Reads 0 (units (2*m+1)++gap) 0 (units m++gap) := by
  rw [extra]
  simpa only [List.append_nil] using ((left m).join (first true)).join sepRight

private theorem complete {m n : Nat} {v : Bits} (g : Reads 0 (front m n) 0 v) :
    FirstMark (round m n) (span m n-1) := by
  have l := length m n
  rw [queue,List.length_append,show stop.length=3 from rfl] at l
  rw [show span m n-1=(front m n).length+2 by omega]
  exact (g stop).transfer (rings v)

theorem sameReads (m n : Nat) (h : m%2=n%2) :
    Reads 0 (queue m n) 0 (queue (m/2) (n/2)) := by
  rcases (by omega : (m=2*(m/2) ∧ n=2*(n/2)) ∨
      (m=2*(m/2)+1 ∧ n=2*(n/2)+1)) with ⟨a,b⟩|⟨a,b⟩
  · have p := (((even (m/2)).join (right (n/2))).join finish)
    rw [←a,←b] at p
    exact p
  have p := (((odd (m/2)).join ((left (n/2)).join (first true))).join finish)
  rw [←extra,←a,←b,List.append_nil] at p
  exact p

theorem same (m n : Nat) (h : m%2=n%2) :
    Clear (round m n) (span m n) (round (m/2) (n/2)) := by
  rw [←length]
  exact (sameReads m n h).whole

theorem differentReads (m n : Nat) (h : m%2≠n%2) :
    ∃ v, Reads 0 (front m n) 0 v := by
  rcases (by omega : (m=2*(m/2) ∧ n=2*(n/2)+1) ∨
      (m=2*(m/2)+1 ∧ n=2*(n/2))) with ⟨a,b⟩|⟨a,b⟩
  · have p := (even (m/2)).join ((right (n/2)).join (other true))
    rw [←extra,←a,←b] at p
    exact ⟨_,p⟩
  have p := (odd (m/2)).join (left (n/2))
  rw [←a,←b] at p
  exact ⟨_,p⟩

theorem different (m n : Nat) (h : m%2≠n%2) :
    FirstMark (round m n) (span m n-1) := by
  obtain ⟨_,p⟩ := differentReads m n h
  exact complete p

theorem compare (m n : Nat) : Reaches (round m n) ↔ m≠n := by
  generalize e : m+n=t
  induction t using Nat.strongRecOn generalizing m n with
  | ind t ih =>
    by_cases z : t=0
    · rw [show m=0 by omega,show n=0 by omega]
      exact iff_of_false ((same 0 0 rfl).cycle (by decide)) (by simp)
    by_cases h : m%2=n%2
    · rw [(same m n h).continue,ih (m/2+n/2) (by omega) _ _ rfl]
      omega
    exact iff_of_true ⟨_,(different m n h).1⟩ (by omega)

end Rule30.Rotor.Front.Pair.Compass.Bell.Aperture.Digits
