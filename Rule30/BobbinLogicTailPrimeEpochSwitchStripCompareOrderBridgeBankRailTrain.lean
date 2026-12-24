import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankRailContact

/-! All four combinations with one common transfer sign. On every
stretch, the source tracks the base stretch from the earliest
settled date, with either identical or complementary contents. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Rail
open Carrier (Agree ray)
open Trio (bit)

def tracking (x : Row) (s i v : Nat) (b : Bool) :=
  ∀t : Nat,s≤t → Agree (↑i-1) (ray x (t+v)) (ray x t) ∧
    bit x i (t+v)=(bit x i t ^^ b)

def choices (p h v : Nat) := v=0 ∨ v=p ∨ v=h ∨ v=p+h

def train (x : Row) (s i j p h d u : Nat) (sign : Bool) :=
  ∀q r : Bool,∃v : Nat,choices p h v ∧
    ∀k : Nat,
      let z := v+(h+h)*k
      tracking x s i z (bit x i u ^^ q) ∧ Contact x i j (u+z) d q r sign

variable {x : Row} {s i j p h u d v : Nat} {q r sign : Bool}

theorem timing (a : Pair x s i j p h) (b : choices p h v) :
    ∃e : Bool,tracking x s i v e := by
  rcases b with g|g|g|g
  · subst v
    exact ⟨false,fun _ _ => ⟨fun _ _ => rfl,(Bool.xor_false _).symm⟩⟩
  · subst v
    exact ⟨true,fun t l => ⟨(a.left t l).lower,(a.left t l).flip.trans
      (Bool.xor_true _).symm⟩⟩
  · subst v
    refine ⟨false,?_⟩
    intro t l
    exact ⟨fun z g => leftAt a l _ (by omega),(leftAt a l _ (by omega)).trans
      (Bool.xor_false _).symm⟩
  subst v
  refine ⟨true,?_⟩
  intro t l
  have z := leftAt a (u:=t+p) (by omega)
  rw [←Nat.add_assoc]
  exact ⟨fun y g => (z _ (by omega)).trans ((a.left t l).lower _ g),
    (z _ (by omega)).trans ((a.left t l).flip.trans (Bool.xor_true _).symm)⟩

theorem track (a : Pair x s i j p h) (b : choices p h v) (l : s≤u)
    (f : bit x i (u+v)=q) (k : Nat) : tracking x s i (v+(h+h)*k) (bit x i u ^^ q) := by
  obtain ⟨e,z⟩ := timing a b
  have g := (z u l).2
  rw [f] at g
  have r := a.order
  rw [g,←Bool.xor_assoc,Bool.xor_self,Bool.false_xor]
  intro t c
  have h := rightAt a (u:=t+v) (by omega) k
  rw [←Nat.add_assoc]
  exact ⟨fun y d => (h _ (by omega)).trans ((z t c).1 _ d),
    (h _ (by omega)).trans (z t c).2⟩

theorem line (a : Pair x s i j p h) (l : s≤u) (g : j=i+2*d+2)
    (e : source x (u+d) j≠source x (u+d+p) j) :
    train x s i j p h d u (bit x i u ^^ source x (u+d) j) := by
  intro q r
  obtain ⟨m,k,_,f,b⟩ := sender a l e q
  obtain ⟨v,z,_,c⟩ := receiver a (u:=m) (by omega) f b r
  have y : choices p h (v-u) := by unfold choices;omega
  have eq : u+(v-u)=v := Nat.add_sub_of_le (by omega)
  refine ⟨v-u,y,?_⟩
  intro n
  refine ⟨track a y l (by rw [eq];exact c.1) n,?_⟩
  dsimp only
  rw [←Nat.add_assoc,eq]
  exact realize a (by omega) g (again a (u:=v) (by omega) c n)

theorem route (a : Pair x s i j p h) (l : s≤u) (g : j=i+2*d+2) :
    ∃v : Nat,u≤v ∧ v<u+j ∧ ∃sign : Bool,train x s i j p h d v sign := by
  obtain ⟨m,b,z,r⟩ := witness a (u:=u+d) (by omega)
  have f : source x (m-d+d) j≠source x (m-d+d+p) j := by
    rwa [Nat.sub_add_cancel (by omega)]
  exact ⟨m-d,by omega,by omega,_,line a (by omega) g f⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Rail
