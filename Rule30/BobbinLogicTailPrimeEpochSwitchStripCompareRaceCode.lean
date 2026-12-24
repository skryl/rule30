import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareAgeGate

/-! Two independent input scales. Each is a function of one natural
number. All searches during encoding have a proved finite bound. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Timer.Launch.Age.Race

def findDiff (u v : Marker.Tape) (i : Nat) : Nat → Nat
  | 0 => i
  | f+1 => if u i=v i then findDiff u v (i+1) f else i

private theorem found {u v : Marker.Tape} {j : Nat} (r : differs u v j)
    (i f : Nat) (h : i≤j) (l : j≤i+f) : findDiff u v i f=j := by
  induction f generalizing i with
  | zero => rw [findDiff];omega
  | succ f ih =>
    rw [findDiff]
    by_cases g : i=j
    · subst i;rw [if_neg r.1]
    rw [if_pos (r.2 _ (by omega))]
    exact ih _ (by omega) (by omega)

def index (k : Nat) :=
  let s := literal false
  findDiff (read (word s 0) 0) (read (word s (2^k)) 0) 0 (7+2*2^k)

theorem exactIndex (k : Nat) : rank (literal false) (2^k) (index k) := by
  have p : 0<(2:Nat)^k := Nat.pow_pos (by decide)
  obtain ⟨j,g,h⟩ := locate (literal false) p
  have a : index k=j := found h 0 _ (Nat.zero_le _) (by omega)
  rw [a]
  exact whole (literalAligned _ _) h

private theorem sameIndex {u v : Marker.Tape} {i j : Nat} (h : differs u v i)
    (g : differs u v j) : i=j := by
  rcases Nat.lt_trichotomy i j with p|p|p
  · exact False.elim (h.1 (g.2 i p))
  · exact p
  exact False.elim (g.1 (h.2 j p))

theorem advances (k : Nat) : index k<index (k+1) := by
  obtain ⟨j,f,g⟩ := twice (exactIndex k)
  rw [←Nat.mul_two,←Nat.pow_succ] at g
  rw [←sameIndex (localDepth g) (localDepth (exactIndex (k+1)))]
  exact f

theorem span (k m : Nat) (l : k≤m) : index k+(m-k)≤index m := by
  induction m with
  | zero => simp_all
  | succ m ih =>
    by_cases q : k=m+1
    · subst k;simp
    have a := ih (by omega)
    have b := advances m
    omega

def age (a : Nat) : Nat := 2^(8*a)

def time (a : Nat) := index (8*a)/2

def skip (a : Nat) := 2*(time a%4/2)

def arrivalA (a : Nat) := time a-skip a

def arrivalB (b : Nat) := 4*(time b/4)+2

theorem earlier (a b : Nat) (l : a≤b) : arrivalA a<arrivalB b := by
  have h := span (8*a) (8*b) (by omega)
  unfold arrivalA arrivalB skip time
  omega

theorem later (a b : Nat) (l : b<a) : arrivalB b<arrivalA a := by
  have h := span (8*b) (8*a) (by omega)
  unfold arrivalA arrivalB skip time
  omega

theorem phaseA (a : Nat) : arrivalA a%4<2 := by
  unfold arrivalA skip
  omega

theorem phaseB (b : Nat) : arrivalB b%4=2 := by
  unfold arrivalB
  omega

theorem unbounded (a : Nat) : 4*a≤arrivalA a := by
  have h := span 0 (8*a) (Nat.zero_le _)
  unfold arrivalA skip time
  omega

end Rule30.WriteChain.Strip.Head.Train.Compare.Timer.Launch.Age.Race
