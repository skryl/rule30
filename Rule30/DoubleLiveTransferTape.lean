import Rule30.TwoLiveTap

/-!
Unary transfer tape. Each input unit contributes fixed blocks of beads.
The first train supplies a countdown, a gap and a finite alternating
clock. The second is a single uninterrupted unary countdown. Neither
train contains a decision bit. A single one on the positive side starts
the moving register at X+2Y.
-/
namespace Rule30.Two.Transfer
open Double.Live

def ticks : Nat → List Bool
  | 0 => []
  | n+1 => true::false::ticks n

def first (i j : Nat) : Train := fun n =>
  (List.replicate (i+1) true ++ false::ticks (i+j+1))[n]?.getD false

def second (i j : Nat) : Train := fun n =>
  (List.replicate (2*i+j+3) true)[n]?.getD false

def last (i j : Nat) := i+2+(i+j)

private theorem ticks_at (m n : Nat) :
    (ticks m)[n]?.getD false=decide (n<2*m ∧ n%2=0) := by
  induction m generalizing n with
  | zero => simp [ticks]
  | succ m ih =>
    match n with
    | 0 => rw [decide_eq_true (by omega)];rfl
    | 1 => rw [decide_eq_false (by omega)];rfl
    | k+2 =>
      rw [ticks,List.getElem?_cons_succ,List.getElem?_cons_succ,ih]
      simp only [show k<2*m ∧ k%2=0 ↔ k+2<2*(m+1) ∧ (k+2)%2=0 by omega]

theorem first_drain (i j n : Nat) (a : n≤i+1) :
    first i j n=decide (n≤i) := by
  rw [first]
  by_cases p : n≤i
  · rw [List.getElem?_append_left (by simp;omega),
      List.getElem?_replicate_of_lt (by omega),decide_eq_true p];rfl
  rw [List.getElem?_append_right (by simp;omega),List.length_replicate,
    show n-(i+1)=0 by omega,decide_eq_false p];rfl

theorem first_back (i j k : Nat) :
    first i j (i+2+k)=decide (k<2*(i+j+1) ∧ k%2=0) := by
  rw [first,List.getElem?_append_right (by simp;omega),List.length_replicate,
    show i+2+k-(i+1)=k+1 by omega,List.getElem?_cons_succ,ticks_at]

theorem second_at (i j n : Nat) : second i j n=decide (n≤last i j) := by
  rw [second,List.getElem?_replicate,last]
  split
  · rw [decide_eq_true (by omega)];rfl
  rw [decide_eq_false (by omega)];rfl

def build (i j : Nat) : Job where
  b := first i j
  c := second i j
  word := 2^(64*(i+2*j))
  bound := 3*i+2*j+4
  stopB := by
    intro n a
    obtain ⟨k,rfl⟩ : ∃ k, n=i+2+k := ⟨n-(i+2),by omega⟩
    rw [first_back,decide_eq_false (by omega)]
  stopC := by
    intro n a
    rw [second_at,last,decide_eq_false (by omega)]

def input (i j : Nat) := List.replicate i true ++ List.replicate j false
def load (w : List Bool) := build (w.count true) (w.count false)
def encoder := encoding load
def install (i j : Nat) := encoder.row (input i j)

theorem prepare (i j : Nat) :
    install i j=seed (first i j) (second i j) (2^(64*(i+2*j))) := by
  rw [install,encoder,encoded]
  simp [input,load,List.count_replicate,build]

theorem initial (i j : Nat) : Fits (install i j) (first i j) (second i j) := by
  rw [prepare]
  exact fits_seed _ _ _

def launch (i j n : Nat) := run (install i j) (64*n)

theorem fresh (i j n : Nat) :
    Fits (launch i j n) (drop (first i j) n) (drop (second i j) n) :=
  (initial i j).after n

theorem alarm_at (i j t : Nat) :
    (detector false).fires (run (install i j) t) ↔
      t=64*last i j+59 ∧ (i+j)%2=0 := by
  rw [(initial i j).event]
  simp only [second_at,decide_eq_true_eq,decide_eq_false_iff_not]
  constructor
  · rintro ⟨n,e,f,g,_,k⟩
    have a : n=last i j := by omega
    rw [a,last,first_back,decide_eq_true_eq] at f
    exact ⟨by omega,f.2⟩
  rintro ⟨e,h⟩
  refine ⟨last i j,e,?_,by omega,?_,by omega⟩
  · rw [last,first_back,decide_eq_true (by omega)]
  rw [last,Nat.add_assoc (i+2),first_back,decide_eq_false (by omega)]

theorem fires (i j n t : Nat) :
    (detector false).fires (run (launch i j n) t) ↔
      64*n+t=64*last i j+59 ∧ (i+j)%2=0 := by
  rw [launch,← run_add,alarm_at]

def odd (k : Nat) := decide (k%2=1)

theorem odd_next (k : Nat) : odd (k+1)=(!odd k) := by
  by_cases p : k%2=1
  · simp only [odd,decide_eq_true p,decide_eq_false (show ¬(k+1)%2=1 by omega)];rfl
  simp only [odd,decide_eq_false p,decide_eq_true (show (k+1)%2=1 by omega)];rfl

theorem drain_test (i j n : Nat) (a : n≤i) :
    launch i j n (-121)=decide (i-n=0) := by
  have h := (fresh i j n).taps
    (by rw [drop,first_drain _ _ _ (by omega),decide_eq_true (by omega)])
    (by rw [drop,second_at,last,decide_eq_true (by omega)])
  rw [h.1,drop,first_drain _ _ _ (by omega)]
  by_cases p : n=i
  · rw [decide_eq_false (by omega),decide_eq_true (by omega)];rfl
  rw [decide_eq_true (by omega),decide_eq_false (by omega)];rfl

private def test (r s : Bool) : Train := fun n => if n=0 then r else s

private def sample (p q : Bool) :=
  (pack (fun k => level (test p (!p)) (test true q) (2+k)) 121).headD false

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem truth : ∀ p q : Bool, sample p q=(!p ^^ q) := by decide +kernel

set_option maxRecDepth 4096 in
private theorem sense {x : Row} {b c : Train} (h : Fits x b c)
    (e : b 1=(!b 0)) (g : c 0=true) :
    run x 2 (-121)=(!b 0 ^^ c 1) := by
  rw [← truth,sample,pack_eq,List.ofFn_succ]
  change run x 2 (-↑(121:Nat))=west _ 121 0
  rw [h.west_at]
  apply west_congr
  intro r l
  rw [Nat.zero_add]
  rcases show (2+r)/64=0 ∨ (2+r)/64=1 by omega with s|s <;>
    simp only [level,s,test,e,g] <;> rfl

theorem clock (i j k : Nat) (a : k≤i+j+1) :
    first i j (i+2+k)=(!odd k) := by
  rw [first_back,odd]
  by_cases p : k%2=1
  · rw [decide_eq_false (by omega),decide_eq_true p];rfl
  rw [decide_eq_true (by omega),decide_eq_false p];rfl

theorem back_test (i j k : Nat) (a : k≤i+j) :
    run (launch i j (i+2+k)) 2 (-121)=(odd k ^^ decide (0<i+j-k)) := by
  rw [sense (fresh i j (i+2+k)) _ _,drop,drop,Nat.add_zero,
    clock _ _ _ (by omega),Bool.not_not,second_at,last]
  · simp only [show i+2+k+1≤i+2+(i+j) ↔ 0<i+j-k by omega]
  · rw [drop,drop,show i+2+k+0=i+2+k by rfl,Nat.add_assoc (i+2),clock _ _ _ (by omega),
      clock i j k (by omega),odd_next]
  rw [drop,second_at,last,decide_eq_true (by omega)]

/-- The alternating phase is present at a fixed site for either
instruction of the second loop. -/
theorem phase (i j k d : Nat) (a : k≤i+j) (l : d=2 ∨ d=3) :
    run (launch i j (i+2+k)) d (-↑(57-d:Nat))=(odd k ^^ decide (d=2)) := by
  rw [(fresh i j (i+2+k)).west_at,west_gap _ _ _ (by omega)
    (fun r u v => level_high _ _ (by omega) (by omega)),
    show d+(57-d)=64*0+57 by omega,level_b,drop,Nat.add_zero,
    clock _ _ _ (by omega),Bool.not_not]
  simp only [show (57-d)%2=1 ↔ d=2 by omega]

end Rule30.Two.Transfer
