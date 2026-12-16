import Rule30.ForwardLoomCarouselRun

/-! Finite input intervals use a finite western strip and a constant
initial register. The compiler has no argument for any future answer. -/
namespace Rule30.ForwardLoom.Carousel
open HiddenTile.Holly
open Routing.Op (Pins)

def length (d n : Nat) := ready d+stride d*n
def short (v : Row) (d : Nat) (j : Int) (n : Nat) :=
  pack (load (boot v d j) (build v d j n)) (bits false false false)
def edge (d n : Nat) : Int := -19*↑(length d n)
def patch (v : Row) (d : Nat) (j : Int) (n : Nat) : Row :=
  fun i => if i<edge d n then false else short v d j n i

theorem segment (v : Row) (d : Nat) (j : Int) (n : Nat) :
    Pins (deck v d j) (19*(stride d*n)) (build v d j n) := by
  induction n generalizing j with
  | zero => intro i h l;omega
  | succ n ih =>
    have h := preserved (stage v d j) (ih (j+1))
    rw [stageCost] at h
    intro i b g
    rw [installed _ _ _ _ g,build]
    apply h _ _ g
    rw [Nat.mul_succ] at b
    omega

theorem agrees (v : Row) (d : Nat) (j : Int) (n : Nat)
    (i : Int) (h : edge d n≤i) : patch v d j n i=board v d j i := by
  rw [patch,if_neg (by omega),short,board,pack,pack]
  by_cases g : i<0
  · have e := preserved (boot v d j) (segment v d j n)
    rw [bootCost] at e
    rw [if_pos g,if_pos g]
    unfold edge length at h
    exact (e _ (by omega) g).symm
  rw [if_neg g,if_neg g]

theorem blank (v : Row) (d : Nat) (j : Int) (n : Nat)
    (i : Int) (h : i<edge d n ∨ 9<i) : patch v d j n i=false := by
  rw [patch]
  split
  · rfl
  rw [short,pack,if_neg (by omega)]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
    (by decide : data (entry (bits false false false))<2^10)
    (Nat.pow_le_pow_right (by decide) (by omega)))

theorem enough {k n : Nat} (d : Nat) (l : k<n) : answer d k≤length d n := by
  have t := Nat.mul_le_mul_left (stride d) (show k+1≤n by omega)
  rw [Nat.mul_succ] at t
  unfold answer date start length
  unfold stride at *
  omega

theorem bounded (v : Row) (d : Nat) (j : Int) {k n : Nat} (l : k<n) :
    run (patch v d j n) (13*answer d k) (7-6*↑(answer d k))=layer v (d+1) (j+↑k) := by
  rw [←(row v d j k).2.2]
  apply light_cone
  intro i h _
  have e := enough d l
  exact agrees _ _ _ _ _ (by unfold edge;omega)

theorem buildOnly {u v : Row} {d n : Nat} {j : Int}
    (g : ∀i,j+1-↑d≤i → i≤j+↑n+↑d → u i=v i) : build u d j n=build v d j n := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    have p : source u d (j+1)=source v d (j+1) := depends (by intros;apply g <;> omega)
    rw [build,build,stage,stage,p,ih (j:=j+1) (by intros;apply g <;> omega)]

theorem rawOnly {u v : Row} {d n : Nat} {j : Int}
    (g : ∀i,j-1-↑d≤i → i≤j+↑n+↑d → u i=v i) : patch u d j n=patch v d j n := by
  have l : source u d (j-1)=source v d (j-1) := depends (by intros;apply g <;> omega)
  have m : source u d j=source v d j := depends (by intros;apply g <;> omega)
  have e : build u d j n=build v d j n := buildOnly (by intros;apply g <;> omega)
  unfold patch short boot
  rw [e,l,m]

end Rule30.ForwardLoom.Carousel
