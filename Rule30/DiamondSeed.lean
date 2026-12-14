import Rule30.DiamondAdvance

/-!
Every instruction data bit and the incoming controller is at exactly
one site of the seed. A finite list can be followed by the same
identity packet forever, giving one common periodic left tail.
-/
namespace Rule30.Diamond
open Packet Plan.Packed
open Forward (put)

def clock (k : Nat) := 288*k
def index (k : Nat) : Int := -148*(k:Int)
def ray (k : Nat) : Int := -436*(k:Int)
def idle : Data := (false,true)
def tail (xs : List Data) : Program := fun k => xs[k]?.getD idle

def seed (p : Program) (c : Bool) := reader.initial c p

theorem init (p : Program) (c : Bool) : Ready (seed p c) 0 c p :=
  reader.initialized valid _ _

theorem base (p : Program) (c : Bool) (k : Nat) :
    seed p c 73=c ∧ seed p c (ray k-89)=(p k).1 ∧ seed p c (ray k-1)=(p k).2 := by
  have a := inputs (init p c) k
  rw [show (0:Int)-436*k=ray k by unfold ray;omega] at a
  exact ⟨read (init p c),a⟩

theorem front (p : Program) (c : Bool) (j : Int) (h : 0≤j) :
    seed p c j=(state c &&& ones 76).testBit j.toNat := by
  simp only [seed,Machine.initial,if_neg (Int.not_lt.mpr h)]
  rfl

theorem blank (p : Program) (c : Bool) (j : Int) (h : 76≤j) :
    seed p c j=false := by
  rw [front _ _ _ (by omega)]
  simp [Nat.testBit_and,show ¬j.toNat<76 by omega]

theorem cells (p : Program) (c : Bool) (k i : Nat) (hi : i<436) :
    seed p c (ray k-436+i)=
      if i=347 then (p k).1 else if i=435 then (p k).2 else stock.testBit i := by
  have e : Has (seed p c) (ray k-436) 436 (packet (p k)) := by
    rw [show ray k-436=reader.start 0 k by
      change -436*(k:Int)-436=0-436*(↑k+1);omega]
    exact (init p c).tape k
  rw [← e i hi,(literal c (p k) i).2]

theorem locate (j : Int) (h : j<0) :
    ∃ k i : Nat, i<436 ∧ j=ray k-436+i := by
  let k := (-j-1).toNat/436
  let i := 435-(-j-1).toNat%436
  exact ⟨k,i,by unfold i;omega,by unfold ray i k;omega⟩

theorem earlier {p q : Program} (c : Bool) {k : Nat} (h : ∀ i<k,p i=q i)
    (j : Int) (hj : ray k≤j) : seed p c j=seed q c j := by
  by_cases pos : 0≤j
  · rw [front _ _ _ pos,front _ _ _ pos]
  obtain ⟨n,i,hi,e⟩ := locate j (by omega)
  have lt : n<k := by unfold ray at *;omega
  rw [e,cells _ _ _ _ hi,cells _ _ _ _ hi,h _ lt]

def left (i : Int) := (packet idle).testBit (i%436).toNat

theorem period (j : Int) : left (j-436)=left j := by
  rw [left,left,show (j-436)%436=j%436 by omega]

theorem fixed (xs : List Data) (c : Bool) (j : Int) (h : j<ray xs.length) :
    seed (tail xs) c j=left j := by
  obtain ⟨k,i,hi,e⟩ := locate j (by unfold ray at h;omega)
  have ge : xs.length≤k := by unfold ray at *;omega
  have eq : tail xs k=idle := by simp [tail,List.getElem?_eq_none ge]
  have loc : (j%436).toNat=i := by unfold ray at e;omega
  rw [left,loc,e,cells _ _ _ _ hi,eq,(literal c idle i).2]

def alter (p : Program) (k : Nat) (d : Data) : Program :=
  fun i => if i=k then d else p i

def write (r : Row) (j : Int) (a b : Bool) :=
  put (put r (j-89) a) (j-1) b

theorem loaded (p : Program) (c : Bool) (k : Nat) (a b : Bool) :
    seed (alter p k (a,b)) c=write (seed p c) (ray k) a b := by
  funext j
  by_cases pos : 0≤j
  · have h : ray k≤0 := by unfold ray;omega
    rw [write,put,if_neg (by omega),put,if_neg (by omega),front _ _ _ pos,front _ _ _ pos]
  obtain ⟨l,i,hi,e⟩ := locate j (by omega)
  rw [write,put,put,e,cells _ _ _ _ hi,cells _ _ _ _ hi,alter]
  unfold ray
  by_cases same : l=k
  · subst l
    rw [if_pos rfl]
    by_cases lo : i=347
    · subst i;rw [if_pos rfl,if_neg (by omega),if_pos (by omega)]
    by_cases up : i=435
    · subst i;rw [if_neg (by decide),if_pos rfl,if_pos (by omega)]
    simp only [if_neg lo,if_neg up,if_neg (show -436*(k:Int)-436+↑i≠ -436*k-1 by omega),
      if_neg (show -436*(k:Int)-436+↑i≠ -436*k-89 by omega)]
  rw [if_neg same,if_neg (show -436*(l:Int)-436+↑i≠ -436*k-1 by omega),
    if_neg (show -436*(l:Int)-436+↑i≠ -436*k-89 by omega)]

theorem controller (p : Program) (c d : Bool) :
    seed p d=put (seed p c) 73 d := by
  funext j
  by_cases eq : j=73
  · rw [eq,put,if_pos rfl,(base p d 0).1]
  rw [put,if_neg eq]
  by_cases pos : 0≤j
  · rw [front _ _ _ pos,front _ _ _ pos,Nat.testBit_and,Nat.testBit_and,
      (literal d idle _).1,(literal c idle _).1,if_neg (show j.toNat≠73 by omega),
      if_neg (show j.toNat≠73 by omega)]
  obtain ⟨l,i,hi,e⟩ := locate j (by omega)
  rw [e,cells _ _ _ _ hi,cells _ _ _ _ hi]

end Rule30.Diamond
