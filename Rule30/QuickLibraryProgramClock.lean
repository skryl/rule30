import Rule30.QuickLibraryProgram

/-!
The clock is observed continuously. The gate value is one more
physical cell at the moment of the pulse. The simpler carry tape
has a single contiguous pattern detecting its result directly.
-/
namespace Rule30.Quick.Seven.Library.Train.Program

def clock : Detector where
  start := 13
  pattern := List.ofFn fun i : Fin 20 => (0xa34b7 : Nat).testBit i.val
  nonempty := by intro h;have := congrArg List.length h;simp at this

def index (t : Nat) := (t+616)/630
def offset (t : Nat) := (643-t%630)%630

private def roots (p : Nat) := ((2^630-1)/(2^15-1)) <<< ((28-p)%15)

private def matchesAt (image : Nat) (k : Nat) :=
  if (0xa34b7:Nat).testBit k then image >>> k
  else (2^630-1) ^^^ (image >>> k)

private def filterAt (mask image : Nat) : Nat → Nat
  | 0 => mask
  | k+1 => filterAt mask image k &&& matchesAt image k

set_option exponentiation.threshold 640 in
private theorem matchBit (j : Nat) (l : j<630) (x k : Nat) :
    (matchesAt x k).testBit j=true ↔ x.testBit (j+k)=(0xa34b7:Nat).testBit k := by
  rw [matchesAt]
  cases h : (0xa34b7:Nat).testBit k
  · rw [if_neg (by decide),Nat.testBit_xor,Nat.testBit_two_pow_sub_one,
      decide_eq_true l,Nat.testBit_shiftRight,Nat.add_comm k j]
    cases x.testBit (j+k) <;> decide
  rw [if_pos rfl,Nat.testBit_shiftRight,Nat.add_comm k j]

private theorem filterBit (j : Nat) (l : j<630) (m x k : Nat) :
    (filterAt m x k).testBit j=true ↔
      m.testBit j=true ∧ ∀ i, i<k → x.testBit (j+i)=(0xa34b7:Nat).testBit i := by
  induction k with
  | zero => simp [filterAt]
  | succ k ih =>
    rw [filterAt,Nat.testBit_and,Bool.and_eq_true,ih,matchBit j l]
    constructor
    · rintro ⟨⟨a,b⟩,c⟩
      refine ⟨a,?_⟩
      intro i e
      by_cases h : i=k
      · exact h ▸ c
      exact b _ (by omega)
    rintro ⟨a,b⟩
    exact ⟨⟨a,fun i _ => b i (by omega)⟩,b k (by omega)⟩

private def expected (p : Nat) := if p=7 then 64 else 0

set_option maxRecDepth 3000 in
private theorem offsets : ∀ t : Fin 630,
    (roots (t.val%15)).testBit (offset t.val)=true ∧
    ((expected (t.val%15)).testBit (offset t.val)=true ↔ t.val=7) := by
  decide +kernel

set_option maxHeartbeats 2500000 in
private theorem checkedClock : ∀ (g : Fin 16) (a b : Bool) (p : Fin 15),
    filterAt (roots p.val) (belt.image ⟨g,a,b⟩ p.val) 20 = expected p.val := by
  decide +kernel

theorem observe (p : Int → Word) (t j : Nat) (l : j<20) :
    run (belt.row p) t (13+↑j)=(belt.image (p (index t)) (t%15)).testBit (offset t+j) := by
  have e := (belt.layout p).ray (index t) t (offset t+j) (by
    rw [show belt.width=630 by rfl];unfold offset;omega)
  rw [show (0:Int)-↑belt.width*↑(index t)+↑(offset t+j:Nat)+↑t=13+↑j by
    rw [show belt.width=630 by rfl];unfold index offset;omega] at e
  exact e

theorem fires (p : Int → Word) (t : Nat) :
    clock.fires (run (belt.row p) t) ↔ t%630=7 := by
  let q := p (index t)
  have e := offsets ⟨t%630,by omega⟩
  dsimp only at e
  rw [show (t%630)%15=t%15 by omega,show offset (t%630)=offset t by
    unfold offset;rw [Nat.mod_mod]] at e
  have h := checkedClock q.g q.a q.b ⟨t%15,by omega⟩
  dsimp only at h
  rw [←e.2,←h,filterBit _ (by unfold offset;omega),e.1,eq_self_iff_true,true_and]
  simp only [Detector.fires,clock,List.get_eq_getElem,List.length_ofFn,List.getElem_ofFn]
  constructor
  · intro f j l
    exact (observe p t j l).symm.trans (f ⟨j,l⟩)
  intro f j
  exact (observe p t j j.isLt).trans (f _ j.isLt)

theorem results (w : List Word) (t : Nat) (v : Bool) :
    let z := run (code.row (bits w)) t
    clock.fires z ∧ z 350=v ↔
    ∃ n : Nat, t=630*n+7 ∧ answer (data w n)=v := by
  dsimp only
  rw [encoded,fires]
  have e (n : Nat) : run (belt.row (data w)) (630*n+7) 350=answer (data w n) := by
    rw [run_add];exact (station _ _).2
  constructor
  · rintro ⟨h,g⟩
    have a : t=630*(t/630)+7 := by omega
    exact ⟨t/630,a,(e _).symm.trans (by rw [←a];exact g)⟩
  rintro ⟨n,rfl,h⟩
  exact ⟨by omega,(e _).trans h⟩

end Rule30.Quick.Seven.Library.Train.Program
