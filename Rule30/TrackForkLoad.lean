import Rule30.TrackForkPulse

/-! Preparing one command in the western half-line. All payloads use
the same inlet and the same timing up to the substitution. -/
namespace Rule30.TrackFork
open TrackBrake
set_option Elab.async false

def message (e q : Bool) : West := fun n => digit (mask e q) (79-n)
def seed (b e q : Bool) (d : Nat) (j : Int) : Bool :=
  if j<0 then prior (message e q) (stop d) (-1-j).toNat else decide (j=0) && b

theorem shield (d : Nat) (b e q : Bool) (j : Int) (l : -2*stop d≤j) :
    seed b e q d j=digit b.toNat j := by
  rw [←simple b (stop d) _ l,seed,lane]
  by_cases t : j<0
  · rw [if_pos t,if_pos t,prior_blank _ _ _ (by omega),prior_blank _ _ _ (by omega)]
  rw [if_neg t,if_neg t]

theorem pristine (d k : Nat) (b e q : Bool) (u : k≤2*d+2)
    (j : Int) (l : 0≤j) (h : j<40) :
    view (seed b e q d) (clock k) j=digit (state b (phase k)) j := by
  rw [←running b k _ (by omega)]
  have m : clock k≤stop d := by unfold stop clock;omega
  have g : ∀i,j-2*clock k≤i → i≤j → seed b e q d (0+i)=digit b.toNat i := by
    intro i a _
    rw [Int.zero_add,shield _ _ _ _ _ (by omega)]
  simpa using cone g

theorem stamp (d : Nat) (b e q : Bool) :
    west (view (seed b e q d) (stop d))=message e q := by
  apply prior_exact
  funext n
  rw [west,seed,if_pos (by omega),show (-1-(-1-(n:Int))).toNat=n by omega]

theorem shape (b e q : Bool) (j : Int) :
    digit (stack b e q) j=
      (digit (state b false) (j-80) || digit (mask e q) j) := by
  rw [show digit (state b false) (j-80)=_ from (shifted (state b false) 80 j).symm]
  by_cases h : 0≤j
  · rw [digit,digit,digit,stack,if_pos h,if_pos h,if_pos h,Nat.testBit_or]
  simp [digit,h]

theorem mask_bound (e q : Bool) (j : Int) (l : 80≤j) : digit (mask e q) j=false := by
  have m : mask e q<2^80 := by cases e <;> cases q <;> decide
  rw [digit,if_pos (by omega),←Nat.mod_eq_of_lt m,Nat.testBit_mod_two_pow,
    decide_eq_false (by omega),Bool.false_and]

def align (x : Row) (j : Int) := x (j-80)

theorem aligned (x : Row) (t : Nat) : align (view x t)=view (align x) t := by
  funext j
  induction t generalizing j with
  | zero => rw [start,start]
  | succ t ih =>
    rw [align,tick,tick (align x),←ih,←ih,←ih]
    unfold align
    congr 2 <;> omega

theorem ready (d : Nat) (b e q : Bool) :
    Holds (align (view (seed b e q d) (stop d))) 120 (stack b e q) := by
  intro j u
  rw [align,shape]
  by_cases h : j<80
  · have g := congrFun (stamp d b e q) (79-j).toNat
    rw [west,message,show -1-↑(79-j).toNat=j-80 by omega,
      show 79-↑(79-j).toNat=j by omega] at g
    rw [g,show digit (state b false) (j-80)=false by rw [digit,if_neg (by omega)],Bool.false_or]
  rw [mask_bound _ _ _ (by omega),Bool.or_false,stop,
    pristine _ _ _ _ _ (by omega) _ (by omega) (by omega),
    show phase (2*d+2)=false by unfold phase;rw [decide_eq_false (by omega)]]

theorem local_pair (d : Nat) (b e q : Bool) :
    let x := seed b e q d
    pins (view x (stop d+20)) 0=write b e ∧
    pins (view x (stop d+40)) 0=result b e q := by
  have z (t : Nat) : pins (view (seed b e q d) (stop d+t)) 0=
      peek (iterate (stack b e q) t % 2^120) := by
    have w := carry (ready d b e q) t
    rw [←aligned,←again] at w
    exact w
  exact ⟨(z 20).trans (tables b e q).1,(z 40).trans (tables b e q).2⟩

end Rule30.TrackFork
