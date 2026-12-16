import Rule30.CopperCarillonResult

/-! A stationary three-cycle gives a finite search bound for every dyadic clock tap. No assumption on the western spatial period is needed. -/
namespace Rule30.Copper.Coda
open DoubleRelay.Bobbin
open MovingReel
open CyclicScan hiding first
open HiddenTile.Ivy.Fifo (Word)
open Carillon (Stream Token)
open Ruler (frame)


set_option Elab.async false

def Same (x : Row) (t : Nat) (a : Int) := ∀i≥a,frame x t i=x i

variable {x : Row} {t : Nat} {a : Int}

theorem Same.mul (h : Same x t a) (m : Nat) : Same x (m*t) a := by
  induction m with
  | zero => intro i _;rw [Nat.zero_mul,Ruler.origin]
  | succ m ih =>
    intro i u
    rw [Nat.succ_mul,Nat.add_comm,Ruler.add,Ruler.same h _ i u,ih i u]

theorem Same.later (h : Same x t a) (n : Nat) :
    Same (run x n) t (a+n) := by
  intro i l
  have w := Ruler.same h n (i-↑n) (by omega)
  rw [←Ruler.add,Nat.add_comm,frame,frame,run_add,show i-↑n+↑n=i by omega,
    show i-↑n+↑(n+t:Nat)=i+↑t by omega] at w
  exact w

structure Turns (y : Row) (q : Nat) : Prop where
  long : 2<q
  back : ∀i : Int,i<0 → run y q i=y i
  changed : ∃i : Int,0≤i ∧ i≤2 ∧ run y (q+q) i≠run y q i

theorem incompatible {q : Nat} (g : Turns x q) (h : Same x q (-↑(q+q:Nat))) : False := by
  obtain ⟨i,l,u,w⟩ := g.changed
  have b := g.long
  have t := h (i-↑q) (by omega)
  have v := (h.mul 2) (i-↑(q+q:Nat)) (by omega)
  rw [frame,Int.sub_add_cancel] at t
  rw [Nat.two_mul,frame,Int.sub_add_cancel] at v
  apply w
  rw [v,t,←g.back (i-↑q) (by omega)]
  have f := h (i-↑(q+q:Nat)) (by omega)
  rw [frame,show i-↑(q+q:Nat)+↑q=i-↑q by omega] at f
  exact f.symm

structure Drift (x : Row) (n b : Nat) : Prop where
  turns : ∀j,Turns (run x n) (b*2^j)

def basis (x : Row) (d : Int) (t l : Nat) := frame x t (d-↑l) ^^ x (d-↑l)

def rangeAt (d : Int) (n b j : Nat) := (d+↑n+↑(b*2^j+b*2^j:Nat)).toNat
def find (x : Row) (d : Int) (n b j : Nat) :=
  Odometer.first (basis x d (2^j)) (rangeAt d n b j)

theorem Drift.bound {n b : Nat} {d : Int} (g : Drift x n b) (j : Nat)
    (r : Same x (2^j) d) :
    frame x (2^j) (d-↑(find x d n b j)) ≠ x (d-↑(find x d n b j)) := by
  intro w
  obtain ⟨_,l,e⟩ := Odometer.first_spec (basis x d (2^j)) (rangeAt d n b j)
  have a : basis x d (2^j) (find x d n b j)=false := by rw [basis,w,Bool.xor_self]
  have z : find x d n b j=rangeAt d n b j := e a
  have h : Same x (2^j) (-(↑(b*2^j+b*2^j:Nat):Int)-↑n) := by
    intro i u
    by_cases y : d≤i
    · exact r _ y
    let k := (d-i).toNat
    have m : k≤find x d n b j := by rw [z,rangeAt];unfold k;omega
    have v : basis x d (2^j) k=false := by
      rcases Nat.eq_or_lt_of_le m with q|q
      · rw [q];exact a
      exact l _ q
    rw [basis,show d-↑k=i by unfold k;omega] at v
    exact (show ∀a b : Bool,(a ^^ b)=false → a=b by decide) _ _ v
  have e := (h.later n).mul b
  rw [Int.sub_add_cancel] at e
  exact incompatible (g.turns j) e

end Rule30.Copper.Coda
