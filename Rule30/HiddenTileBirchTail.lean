import Rule30.HiddenTileBirchFeed
import Rule30.Cascade

/-! A common temporal return on the entire western half forces
a spatially periodic exterior. Two adjacent finite histories
determine every history farther west by the left inverse. -/
namespace Rule30.HiddenTile.Birch
open Center.Reverse (word short)

def Returns (x : Row) (u v : Nat) := ∀ i : Int,i≤0 → run x (u+v) i=run x u i

def pairHistory (x : Row) (n m : Nat) : Row := fun i =>
  if i<↑m then run x i.toNat (-1-↑n) else run x (i-↑m).toNat (-↑n)

def EqualPair (x : Row) (m a b : Nat) :=
  ∀ t,t<m → run x t (-1-↑a)=run x t (-1-↑b) ∧ run x t (-↑a)=run x t (-↑b)

variable {x : Row} {a b u v m : Nat}

theorem samePair (h : word (pairHistory x a m) 0 (2*m)=word (pairHistory x b m) 0 (2*m)) :
    EqualPair x m a b := by
  intro t l
  constructor
  · have p := congrArg (fun z : Nat => z.testBit t) h
    dsimp only at p
    rwa [Center.word_bit _ _ (by omega),Center.word_bit _ _ (by omega),Int.zero_add,
      pairHistory,pairHistory,if_pos (by omega),if_pos (by omega),
      show (↑t:Int).toNat=t by omega] at p
  have q := congrArg (fun z : Nat => z.testBit (t+m)) h
  dsimp only at q
  rwa [Center.word_bit _ _ (by omega),Center.word_bit _ _ (by omega),Int.zero_add,
    pairHistory,pairHistory,if_neg (by omega),if_neg (by omega),
    show (↑(t+m)-↑m:Int).toNat=t by omega] at q

theorem EqualPair.previous (h : EqualPair x (u+v) a b) (r : Returns x u v) (l : 0<v) :
    EqualPair x (u+v) (a+1) (b+1) := by
  intro t g
  have e : run x (t+1) (-1-↑a)=run x (t+1) (-1-↑b) := by
    by_cases p : t+1<u+v
    · exact (h _ p).1
    rw [show t+1=u+v by omega,r _ (by omega),r _ (by omega)]
    exact (h _ (by omega)).1
  rw [run,step,step,localRule,localRule,
    show (-1:Int)-↑a+1= -↑a by omega,show (-1:Int)-↑b+1= -↑b by omega,
    (h t g).1,(h t g).2] at e
  rw [show (-1:Int)-↑(a+1)= -1-↑a-1 by omega,show (-1:Int)-↑(b+1)= -1-↑b-1 by omega,
    show -(↑(a+1):Int)= -1-↑a by omega,show -(↑(b+1):Int)= -1-↑b by omega]
  refine ⟨?_,(h t g).1⟩
  exact (show ∀ d f k : Bool,(d ^^ k)=(f ^^ k) → d=f by decide) _ _ _ e

def Exterior (x : Row) (a p : Nat) :=
  ∀ k : Nat,x (-1-↑(a+k+p))=x (-1-↑(a+k))

theorem Returns.exterior (r : Returns x u v) (l : 0<v) :
    ∃ a p,0<p ∧ a+p≤2^(2*(u+v)) ∧ Exterior x a p := by
  obtain ⟨a,b,g,h,e⟩ := Cascade.duplicate (2^(2*(u+v)))
    (fun i => word (pairHistory x i (u+v)) 0 (2*(u+v))) (fun _ => short ..)
  have s := samePair e
  refine ⟨a,b-a,by omega,by omega,?_⟩
  have w (k : Nat) : EqualPair x (u+v) (a+k) (b+k) := by
    induction k with
    | zero => exact s
    | succ k ih => exact ih.previous r l
  intro k
  rw [show a+k+(b-a)=b+k by omega]
  exact ((w k 0 (by omega)).1).symm

theorem Exterior.read {p : Nat} (s : Exterior x a p) (l : 0<p) (k : Nat) :
    x (-1-↑(a+k%p))=x (-1-↑(a+k)) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases g : k<p
    · rw [Nat.mod_eq_of_lt g]
    have f := ih (k-p) (by omega)
    rw [show (k-p)%p=k%p by exact (Nat.mod_eq_sub_mod (by omega)).symm] at f
    rw [f,←s (k-p),show a+(k-p)+p=a+k by omega]

end Rule30.HiddenTile.Birch
