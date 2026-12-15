import Rule30.CompassGrowthCounterDigits

/-!
Eleven crossing phases, seven wave entries. Each phase admits a
single-site edit entirely inside the known periodic material.
The proof is independent of the upper extension.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Digits
open Queue.Flare (Base Wave center phase flight bit)
open Center (word_bit)
open Center.Reverse (word short)

def slots : Nat → Nat × Nat
  | 0 => (0,9)
  | 1 => (0,10)
  | 2 => (0,11)
  | 3 => (1,11)
  | 4 => (2,11)
  | 5 => (3,11)
  | 6 => (3,12)
  | 7 => (4,12)
  | 8 => (5,12)
  | 9 => (6,12)
  | _ => (6,13)

def stage (i : Fin 11) := (slots i.val).1
def offset (i : Fin 11) := (slots i.val).2
def relative (i : Fin 11) : Int := 12+↑(stage i/2)-↑(offset i)

def changed (i : Fin 11) : Row :=
  reversed (fun j => bit (Queue.Flare.phase (stage i)+j)) (relative i)

theorem alignment (i : Fin 11) :
    9≤offset i ∧ offset i≤13 ∧ stage i≤6 ∧
      (stage i+offset i+2)%11=i.val := by decide +revert +kernel

private theorem lookup (i : Fin 11) :
    (flight (stage i%26)).testBit (word (changed i) 0 5)=true := by
  decide +revert +kernel

theorem inject {z : Row} {n : Nat} (i : Fin 11)
    (h : Base z (Queue.Flare.gate (n+1)) (18+39*↑(stage i+1:Nat))) :
    Wave (reversed z (Beacon.edge (n+1)-↑(offset i))) (Queue.Flare.site n) (stage i) := by
  let c := center (Queue.Flare.site n) (stage i)
  let j := Beacon.edge (n+1)-↑(offset i)
  let y := reversed z j
  obtain ⟨l,u,g,_⟩ := alignment i
  have d : j=c+relative i := by
    unfold j c Beacon.edge Queue.Flare.gate center Queue.Flare.site relative;omega
  have r : c≤j := by
    have a : 0≤relative i := (by decide +kernel : ∀ w : Fin 11,0≤relative w) i
    omega
  have f : c+5<Queue.Flare.gate (n+1) := by
    unfold c center Queue.Flare.site Queue.Flare.gate;omega
  have read (k : Int) (a : k<5) : z (c+k)=bit (Queue.Flare.phase (stage i)+k) := by
    rw [h _ (by omega)]
    congr 1
    unfold c center Queue.Flare.site Queue.Flare.gate Queue.Flare.phase
    omega
  constructor
  · intro k a
    change y k=bit (Queue.Flare.phase (stage i)+(k-c))
    change k<c at a
    rw [←read _ (by omega),show c+(k-c)=k by omega]
    exact if_neg (by omega)
  have q : relative i<5 := (by decide +kernel : ∀ w : Fin 11,relative w<5) i
  have cell (k : Int) (a : k<5) : y (c+k)=changed i k := by
    rw [show y=reversed z j by rfl,changed,reversed,reversed,
      Growth.replace,Growth.replace,d,read _ a,read _ (by omega)]
    simp
  have w : word y c 5=word (changed i) 0 5 := by
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases a : k<5
    · rw [word_bit _ _ a,word_bit _ _ a,Int.zero_add,cell _ (by omega)]
    have p := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_gt a)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..) p),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..) p)]
  change (flight (stage i%26)).testBit (word y c 5)=true
  rw [w,lookup]

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Digits
