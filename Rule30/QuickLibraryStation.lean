import Rule30.QuickLibraryRecords

/-!
The fixed 16-cell detector recognizes a carry at the station. A
300-tick advance is exactly a shift to the next record. There are
no reports between requested transfers or beyond a blank end.
-/
namespace Rule30.Quick.Seven.Library.Train

def marker : Detector where
  start := 215
  pattern := List.ofFn fun i : Fin 16 => (0xc65f : Nat).testBit i.val
  nonempty := by intro h;have := congrArg List.length h;simp at this

def index (t : Nat) := (t+84)/300
def offset (t : Nat) := (515-t%300)%300

def view (q : Pair) (r : Nat) :=
  (belt.image q (r%15) >>> offset r)%2^16

set_option maxRecDepth 4000 in
set_option maxHeartbeats 5000000 in
private theorem checked (q : Pair) : ∀ r : Fin 300,
    (view q r.val=0xc65f ↔ r.val=7 ∧ q=(true,true)) := by
  rcases q with ⟨a,b⟩
  cases a <;> cases b <;> decide +kernel

theorem observe (p : Tape) (t j : Nat) (l : j<16) :
    run (belt.row p) t (215+↑j)=(view (p (index t)) (t%300)).testBit j := by
  have e := (belt.layout p).ray (index t) t (offset t+j) (by
    rw [show belt.width=300 by rfl];unfold offset;omega)
  rw [show (0:Int)-↑belt.width*↑(index t)+↑(offset t+j:Nat)+↑t=215+↑j by
    rw [show belt.width=300 by rfl];unfold index offset;omega] at e
  rw [e,view,Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and,
    Nat.testBit_shiftRight,show (t%300)%15=t%15 by omega,
    show offset (t%300)=offset t by unfold offset;rw [Nat.mod_mod]]

theorem fires (p : Tape) (t : Nat) :
    marker.fires (run (belt.row p) t) ↔ view (p (index t)) (t%300)=0xc65f := by
  simp only [Detector.fires,marker,List.get_eq_getElem,List.length_ofFn,List.getElem_ofFn]
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases l : j<16
    · exact (observe p t j l).symm.trans (h ⟨j,l⟩)
    have u : view (p (index t)) (t%300)<2^16 := Nat.mod_lt _ (by decide)
    have a : (2:Nat)^16≤2^j := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le u a),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 0xc65f < (2:Nat)^16) a)]
  intro h j
  rw [observe _ _ _ j.isLt,h]

theorem exactCarry (p : Tape) (t : Nat) :
    marker.fires (run (belt.row p) t) ↔ ∃ n : Nat, t=300*n+7 ∧ p n=(true,true) := by
  rw [fires,checked _ ⟨t%300,by omega⟩]
  dsimp only
  constructor
  · rintro ⟨k,g⟩
    exact ⟨index t,by unfold index;omega,g⟩
  rintro ⟨n,rfl,h⟩
  rw [show index (300*n+7)=n by unfold index;omega]
  exact ⟨by omega,h⟩

theorem report (w : List Pair) (t : Nat) :
    marker.fires (run (code.row (bits w)) t) ↔
      ∃ n : Nat, t=300*n+7 ∧ w[n]?=some (true,true) := by
  rw [encoded,exactCarry]
  apply exists_congr
  intro n
  simp only [data,stream,if_neg (show ¬(↑n:Int)<0 by omega),Int.toNat_ofNat]
  cases w[n]? <;> simp

def advance (p : Tape) : Tape := fun i => p (i+1)
def carry (p : Tape) := p 0=(true,true)

theorem shifted (p : Tape) : run (belt.row p) 300=belt.row (advance p) := by
  have g : belt.Shows (advance p) (run (belt.row p) 300) 0 := by
    intro i j l
    have a := (belt.layout p).repeated 20 (i+1) j l
    rw [show (0:Int)+↑(15*20:Nat)-↑belt.width*(i+1)+↑j=0-↑belt.width*i+↑j by
      rw [show belt.width=300 by rfl];omega] at a
    exact a
  funext i
  simpa only [Int.add_zero] using belt.unique g i

def machine : Simulation advance carry marker where
  Rel p z := z=belt.row p
  finish := by
    rintro p _ rfl g
    exact ⟨7,(exactCarry p 7).mpr ⟨0,rfl,g⟩⟩
  advance := by
    rintro p _ rfl g
    refine ⟨300,by decide,shifted p,?_⟩
    intro j l a
    obtain ⟨n,e,m⟩ := (exactCarry p j).mp a
    rw [show n=0 by omega] at m
    exact g m

theorem correct (w : List Pair) :
    Halts advance carry (data w) ↔ marker.eventually (code.row (bits w)) :=
  machine.correct (encoded w)

end Rule30.Quick.Seven.Library.Train
