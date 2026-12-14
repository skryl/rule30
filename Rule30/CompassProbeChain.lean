import Rule30.CompassProbeTransfer

/-!
All positive launches have a future transfer. One increasing
subsequence of them links each first write to the choice of the
next address. The launches and both observations on the seed
belong to a single orbit.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Probe
open Ruler

def date (i m : Nat) := 2^i*(2*m+1)
def slot (i m : Nat) := target (launch seed (date i m)) (clock.tap i)
def receiver (s t : Nat) := target (launch (arm s true) t) s

theorem present (i m : Nat) : Pass seed (date i m) (clock.tap i) (slot i m) :=
  (nearest i m).pass

theorem delayed (i n j m : Nat)
    (late : 32*date i n+wait (clock.tap i)+5<32*date j m)
    (far : slot i n+4<clock.tap j) :
    Transfer (date i n) (clock.tap i) (slot i n) (date j m) (clock.tap j)
      (slot j m) (receiver (slot i n) (date j m)) :=
  transfer (nearest i n) (nearest j m) late rfl far

theorem distance (i n k : Nat) : slot i n+5+k≤clock.tap (i+(9+k)) := by
  have a := (present i n).near
  have b := growth i (9+k)
  omega

theorem late (i n k m : Nat) (l : date i n<date (i+(9+k)) m) :
    32*date i n+wait (clock.tap i)+5<32*date (i+(9+k)) m := by
  have f := (reach i).2
  unfold date at l ⊢
  rw [Nat.pow_add,Nat.mul_assoc] at l ⊢
  have a := Nat.lt_of_mul_lt_mul_left l
  have b := Nat.mul_le_mul_left (2^i) a
  rw [Nat.mul_succ] at b
  omega

theorem repeats (i n j m : Nat) (order : i+9≤j) (l : date i n<date j m) :
    Transfer (date i n) (clock.tap i) (slot i n) (date j m) (clock.tap j)
      (slot j m) (receiver (slot i n) (date j m)) := by
  obtain ⟨k,rfl⟩ : ∃ k, j=i+(9+k) := ⟨j-i-9,by omega⟩
  exact delayed i n _ m (late i n k m l) (by have := distance i n k;omega)

theorem after (i n k : Nat) : date i n<date (i+(9+k)) n := by
  unfold date
  apply Nat.mul_lt_mul_of_pos_right _ (by omega)
  have p : 2^(i+1)≤2^(i+(9+k)) := Nat.pow_le_pow_right (by decide) (by omega)
  have q := Nat.two_pow_pos i
  rw [Nat.pow_succ] at p
  omega

theorem continues (n : Nat) (pos : 0<n) (k : Nat) :
    ∃ d s m e v u, Transfer n d s m e v u ∧
      s+5+20*k≤e ∧ wait s+10*k≤wait e := by
  obtain ⟨i,r,rfl⟩ := Ruler.decompose n pos
  have a := repeats i r (i+(9+20*k)) r (by omega) (after i r (20*k))
  have b := distance i r (20*k)
  exact ⟨_,_,_,_,_,_,a,b,by unfold wait;omega⟩

def pulse (k : Nat) := date (9*k) 0
def entry (k : Nat) := clock.tap (9*k)
def result (k : Nat) := slot (9*k) 0

theorem chain (k : Nat) :
    Transfer (pulse k) (entry k) (result k) (pulse (k+1)) (entry (k+1))
      (result (k+1)) (receiver (result k) (pulse (k+1))) := by
  unfold pulse entry result
  rw [Nat.mul_succ]
  exact repeats (9*k) 0 _ 0 (by omega) (after (9*k) 0 0)

theorem growing (k : Nat) : 9*k≤entry k ∧ result k+7≤result (k+1) := by
  have a := chain k
  have b := a.separate
  have c := a.second.near
  exact ⟨(reach _).1,by omega⟩

end Rule30.Rotor.Front.Pair.Compass.Probe
