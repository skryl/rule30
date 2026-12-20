import Rule30.TrackSpoolLineEnd

/-! Recover d from physical sites on any row of a marked trajectory.
The rightmost discrepancy propagates at speed one. Checking another
2t+42 sites to its east rules out every spurious candidate inside
the light cone. The observer is supplied the tick t and a search
budget. It need not know d or the control bit. -/
namespace Rule30.TrackSpool.Line
set_option Elab.async false
set_option maxHeartbeats 1000000

def tip (d t : Nat) := center d+30+t
def pureAt (t : Nat) := Pulse.base (2+3*t)
def differs (x : Row) (t : Nat) (i : Int) := x i ^^ pureAt t i
def flag (x : Row) (t e : Nat) :=
  differs x t (tip e t) && (List.range (2*t+42)).all
    (fun r => !differs x t (tip e t+1+r))
def find (x : Row) (t fuel : Nat) := (List.range fuel).find? (flag x t)
def decode (x : Row) (t fuel k : Nat) (y : Bool) :=
  (find x t fuel).map (fun e => read x (center e) e k y)

structure Region (x : Row) (d t : Nat) : Prop where
  last : differs x t (tip d t)=true
  west : ∀ i,i<tip d t-↑(2*t+42:Nat) → differs x t i=false
  east : ∀ i,tip d t<i → differs x t i=false

variable {d e t : Nat} {x : Row}

theorem increasingCenter (h : e<d) : center e<center d := by
  have r (n : Nat) : target n=12*2^(n+1+stop n) := by
    rw [target,index,scale,if_neg (by unfold stop;omega)]
    rfl
  have u : target e<target d := by
    rw [r,r]
    have p : 2^(e+1+stop e) *2≤2^(d+1+stop d) := by
      rw [←Nat.pow_succ]
      exact Nat.pow_le_pow_right (by decide) (by unfold stop;omega)
    have q := Nat.two_pow_pos (e+1+stop e)
    omega
  have a := Front.ordered u
  unfold center;omega

theorem outside (d : Nat) (b : Bool) (i : Int)
    (h : i<center d-12 ∨ center d+30<i) : marked d b i=Pulse.base 2 i := by
  rw [marked,Window.setAt,if_neg (by omega),Front.initial,Window.setAt,if_neg (by omega),
    Pulse.base,Pulse.base]
  apply decide_eq_decide.mpr
  unfold center;omega

theorem support (d t : Nat) (b : Bool) : Region (run (marked d b) t) d t := by
  have w : ∀i,i<center d-12 → marked d b i=Pulse.base 2 i :=
    fun i h => outside _ _ _ (Or.inl h)
  have e : ∀i,center d+30<i → marked d b i=Pulse.base 2 i :=
    fun i h => outside _ _ _ (Or.inr h)
  have s : pureAt t=run (Pulse.base 2) t := (Pulse.travel 2 t).symm
  constructor
  · rw [differs,s,tip,Lanes.leading (b:=center d+30+2*t) (fun i h _ => e i h) t (by omega),
      marked,Window.setAt,if_pos rfl,Pulse.base,decide_eq_true (by unfold center;omega)]
    rfl
  · intro i h
    unfold tip at h
    rw [differs,s,Window.upstream w _ _ (by omega),Bool.xor_self]
  intro i h
  rw [differs,s,Window.downstream e _ _ h,Bool.xor_self]

theorem correct (g : Region x d t) (e : Nat) :
    flag x t e=decide (e=d) := by
  rcases Nat.lt_trichotomy e d with h|rfl|h
  · have p : tip e t<tip d t := by have := increasingCenter h;unfold tip;omega
    rw [decide_eq_false (by omega),flag]
    by_cases a : tip e t<tip d t-↑(2*t+42:Nat)
    · rw [g.west _ a];rfl
    let r := (tip d t-(tip e t+1)).toNat
    have l : r<2*t+42 := by unfold r;omega
    have f : tip e t+1+r=tip d t := by unfold r;omega
    cases q : (List.range (2*t+42)).all (fun r => !differs x t (tip e t+1+r))
    · rw [Bool.and_false]
    have k := List.all_eq_true.mp q r (List.mem_range.mpr l)
    rw [f,g.last] at k;contradiction
  · rw [flag,g.last,decide_eq_true rfl,Bool.true_and,List.all_eq_true]
    intro r _
    rw [g.east _ (by omega)];rfl
  have p : tip d t<tip e t := by have := increasingCenter h;unfold tip;omega
  rw [flag,g.east _ p,decide_eq_false (by omega)];rfl

theorem recover (g : Region x d t) (fuel : Nat) :
    find x t fuel=if d<fuel then some d else none := by
  induction fuel with
  | zero => simp [find]
  | succ n ih =>
    rw [find,List.range_succ,List.find?_append,←find,ih]
    rcases Nat.lt_trichotomy n d with h|rfl|h
    · rw [if_neg (by omega),if_neg (by omega)]
      simp [correct g,Nat.ne_of_lt h]
    · rw [if_neg (by omega),if_pos (by omega)]
      simp [correct g]
    rw [if_pos h,if_pos (by omega)]
    rfl

theorem observable (d k fuel : Nat) (b y : Bool) :
    let t := date d k y
    decode (run (marked d b) t) t fuel k y=
      if d<fuel then some (iterateSource CTS.next (source d b)
        (DoubleRelay.Bobbin.Code.elapsed (source d b) (2*k+y.toNat))) else none := by
  dsimp only
  rw [decode,recover (support _ _ _)]
  split
  · exact congrArg some (allDates _ _ _ _)
  rfl

end Rule30.TrackSpool.Line
