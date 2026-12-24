import Rule30.BobbinLogicTailPrimeEpochSwitchStripTrainWire

/-! Two independent unary positions. The sender starts 48 sites
farther west for each unit of the first count. The receiver starts
24 sites farther east for each unit of the second. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare

def distance (a b : Nat) := 4*a+2*b

def west (a : Nat) : Int := -9-48*↑a

def east (b : Nat) : Int := 3+24*↑b

def background (i : Int) := decide (i%4=2)

def input (a b : Nat) (s d : Bool) (v : Word) : Row := fun i =>
  if i<west a then background i else
  if i<west a+12 then atBit (register true s++[true]) (i-west a).toNat else
  if i<east b then background i else atBit (register true d++v) (i-east b).toNat

theorem independentWest (a b c : Nat) (s d q : Bool) (v w : Word)
    (i : Int) (h : i<3) : input a b s d v i=input a c s q w i := by
  have l (n : Nat) : i<east n := by unfold east;omega
  rw [input,input,if_pos (l b),if_pos (l c)]

theorem independentEast (a b c : Nat) (s d q : Bool) (v : Word)
    (i : Int) (h : 3≤i) : input a b s d v i=input c b q d v i := by
  have l (n : Nat) : west n+12≤i := by unfold west;omega
  rw [input,input,if_neg (by have := l a;omega : ¬i<west a),if_neg (Int.not_lt.mpr (l a)),
    if_neg (by have := l c;omega : ¬i<west c),if_neg (Int.not_lt.mpr (l c))]

private theorem keep (u v : Word) {j : Nat} (h : j<u.length) :
    atBit (u++v) j=atBit u j := by
  induction u generalizing j with
  | nil => simp at h
  | cons a u ih =>
    cases j with
    | zero => rfl
    | succ j => exact ih (by simpa using h)

private theorem before (s : Bool) (v : Word) {j : Nat} (h : j<12) :
    atBit (register true s++true::v) j=atBit (register true s++[true]) j := by
  have a := keep (register true s++[true]) v (j:=j) h
  rwa [List.append_assoc,List.singleton_append] at a

private theorem after (s : Bool) (v : Word) (j : Nat) :
    atBit (register true s++true::v) (j+12)=atBit v j := rfl

theorem layout (a b : Nat) (s d : Bool) (v : Word) (i : Int) :
    input a b s d v i=wire (distance a b) true s true d v (i-west a) := by
  rw [input,wire,system,field]
  by_cases l : i<west a
  · rw [if_pos l,if_pos (by omega),background]
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq,decide_eq_true_eq]
    unfold west
    omega
  rw [if_neg l,if_neg (by omega : ¬i-west a<0)]
  by_cases k : i<west a+12
  · rw [if_pos k]
    exact (before s _ (j:=(i-west a).toNat) (by omega)).symm
  rw [if_neg k,show (i-west a).toNat=(i-west a-12).toNat+12 by omega,after]
  have g := atField (register true d++v) (distance a b) (i-east b)
  rw [show i-east b+12*↑(distance a b)=i-west a-12 by unfold distance east west;omega,
    field,if_neg (by omega)] at g
  rw [g,field]
  by_cases y : i<east b
  · rw [if_pos y,if_pos (by omega),background]
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq,decide_eq_true_eq]
    unfold east
    omega
  rw [if_neg y,if_neg (by omega)]

theorem aligned (a b : Nat) (s d : Bool) (v : Word) (t : Nat) (j : Int) :
    Rule30.run (input a b s d v) t j=
      Rule30.run (wire (distance a b) true s true d v) t (j-west a) := by
  induction t generalizing j with
  | zero => exact layout _ _ _ _ _ _
  | succ t ih =>
    rw [Rule30.run,Rule30.run,Rule30.step,Rule30.step,ih,ih,ih,
      show j-1-west a=j-west a-1 by omega,show j+1-west a=j-west a+1 by omega]

theorem approaching (a b : Nat) (s d : Bool) (v : Word) (k : Nat)
    (h : k≤distance a b) :
    channel (Rule30.run (input a b s d v) (8*k)) (-48*↑a+8*↑k)
      (signal s (line (distance a b-k) (register true (result true d k)++
        store true d v k))) := by
  have p := transit k (distance a b-k) true s true d v
  rw [Nat.add_sub_of_le h] at p
  intro j
  rw [aligned,show (-48:Int)*↑a+8*↑k+↑j-west a=9+8*↑k+↑j by unfold west;omega]
  exact p j

end Rule30.WriteChain.Strip.Head.Train.Compare
