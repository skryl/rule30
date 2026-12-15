import Rule30.QuickIslandsPulse

/-! A delay before the next operation preserves the bit.
The first 240k cells of the controller depend only on its first
k operations, for finite and infinite streams alike. -/
namespace Rule30.Quick.Islands
open Decade (Rail Schedule pairs pull rewind)
open Lifetime (ground Aligned background)

structure Op where
  first : Bool
  second : Bool
  deriving DecidableEq, Repr

def blank : Op := ⟨false,false⟩
def toggle (a : Bool) : Op := ⟨a,false⟩
def inspect (a : Bool) : Op := ⟨a,a⟩
def Op.next (o : Op) (v : Bool) := (v ^^ o.first) ^^ o.second
def Op.report (o : Op) (v : Bool) := o.second && !(v ^^ o.first)
def Op.west (o : Op) (r : Rail) := before (phase o.first o.second) r

def base := ground 11
abbrev Plan := Nat → Op

private theorem restore :
    before passive (ground 26)=ground 11 := by
  have a : ∀ i : Fin 15,rest i.val=Lifetime.cmd (11+i.val) := by decide +kernel
  have aux (n i : Nat) (l : i+n=15) :
      rewind (ground 26) rest i n=ground (11+i) := by
    induction n generalizing i with
    | zero => rw [show i=15 by omega];rfl
    | succ n ih =>
      have b : rest i=Lifetime.cmd (11+i) := a ⟨i,by omega⟩
      rw [rewind,ih _ (by omega),b,show 11+(i+1)=11+i+1 by omega,Lifetime.restore]
  exact aux 15 0 rfl

theorem blank_base : blank.west base=base := by
  have p : before passive base=base := by
    have z := restore
    rw [Lifetime.period 11] at z
    exact z
  have q : before pair base=base := by rw [pair,together,p,p]
  have g : before idle base=base := by rw [idle,together,q,q]
  change before (chain idle (chain (chain idle idle) idle)) base=base
  rw [together,together,together,g,g,g,g]

theorem Op.aligned {r : Rail} {a : Nat} (h : Aligned r a) (o : Op) :
    Aligned (o.west r) (a+4290) := by
  rw [west,before,span]
  exact Lifetime.short.mul 10 _ _ h _ _

def Near (r s : Rail) (n : Nat) := ∀ i<n,r i=s i

variable {r s : Rail} {m n : Nat}

theorem Near.more (h : Near r s n) (p : Decade.Pair) :
    Near (pull r p) (pull s p) (n+1) := by
  have a (i : Nat) (l : i≤n) : pairs r p i=pairs s p i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [pairs,pairs,h i l,ih (by omega)]
  exact fun i l => congrArg Prod.fst (a i (by omega))

theorem Near.add (h : Near r s n) (f : Schedule) (t k : Nat) :
    Near (rewind r f t k) (rewind s f t k) (n+k) := by
  induction k generalizing t with
  | zero => exact h
  | succ k ih => exact (ih (t+1)).more (f t)

theorem Near.block (h : Near r s n) (o : Op) : Near (o.west r) (o.west s) (n+240) := by
  rw [Op.west,Op.west,before,before,span]
  exact h.add _ _ _

def line (P : Plan) (i : Nat) : Nat → Rail
  | 0 => base
  | n+1 => (P i).west (line P (i+1) n)

def rail (P : Plan) (i : Nat) : Rail := fun j => line P i (j+1) j

private theorem clip (P : Plan) (i n m : Nat) (l : n≤m) :
    Near (line P i n) (line P i m) (240*n) := by
  induction n generalizing i m with
  | zero => exact fun j h => False.elim (by omega)
  | succ n ih =>
    obtain ⟨m,rfl⟩ : ∃ k,m=k+1 := ⟨m-1,by omega⟩
    rw [line,line,Nat.mul_succ]
    exact (ih _ _ (by omega)).block _

theorem crop (P : Plan) (i n : Nat) : Near (rail P i) (line P i n) (240*n) := by
  intro j l
  by_cases a : j+1≤n
  · exact clip P i (j+1) n a j (by omega)
  exact (clip P i n (j+1) (by omega) j l).symm

theorem unroll (P : Plan) (i : Nat) : rail P i=(P i).west (rail P (i+1)) := by
  funext j
  rw [rail,line]
  exact ((crop P (i+1) j).block _ j (by omega)).symm

theorem joint (P Q : Plan) (i n : Nat) (h : ∀ j,i≤j → j<i+n → P j=Q j) :
    Near (rail P i) (rail Q i) (240*n) := by
  induction n generalizing i with
  | zero => exact fun j l => False.elim (by omega)
  | succ n ih =>
    rw [unroll P i,unroll Q i,h i (by omega) (by omega),Nat.mul_succ]
    exact (ih (i+1) (by intro j a b;exact h j (by omega) (by omega))).block _

theorem remaining (P Q : Plan) (i : Nat) (h : ∀ j≥i,P j=Q j) :
    rail P i=rail Q i := by
  funext j
  exact joint P Q i (j+1) (fun k l _ => h k l) _ (by omega)

theorem empty (P : Plan) (i : Nat) (h : ∀ j≥i,P j=blank) : rail P i=base := by
  have a (m t : Nat) (l : i≤t) : line P t m=base := by
    induction m generalizing t with
    | zero => rfl
    | succ m ih => rw [line,ih _ (by omega),h _ l,blank_base]
  funext j
  exact congrFun (a (j+1) i (by omega)) _

theorem settled (P : Plan) (i n : Nat) (h : ∀ j≥i+n,P j=blank) :
    Aligned (rail P i) (16+4290*n) := by
  induction n generalizing i with
  | zero =>
    rw [empty P i (by exact h)]
    exact fun _ => rfl
  | succ n ih =>
    rw [unroll,Nat.mul_succ,←Nat.add_assoc]
    exact Op.aligned (ih (i+1) (by intro j l;exact h j (by omega))) _

def width (n : Nat) := 16+4290*n

theorem far (P : Plan) (n : Nat) (h : ∀ j≥n,P j=blank) (k : Nat) (l : width n≤k) :
    rail P 0 k=base k := by
  have a := settled P 0 n (by simpa using h) (k-width n)
  unfold width at *
  rw [Nat.sub_add_cancel l] at a
  have period (i m : Nat) : background (i+4290*m)=background i := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [show i+4290*(m+1)=i+4290*m+2145+2145 by omega,
        Lifetime.periodic,Lifetime.periodic,ih]
  rw [a,←period _ n,Lifetime.background,show k-(16+4290*n)+4290*n+16=k by omega]
  rfl

end Rule30.Quick.Islands
