import Rule30.GridDelayFiveStates

/-!
A read rule on the five-cell orbit. Starting at the first high west
of the marker, wait until the marker reappears with the interval to
that address clear. Then take the new first high. The rule itself
uses neither times nor an address table. A single-site intervention
in a skipped interval changes the destination while preserving the
start and the time of return.
-/
namespace Rule30.Grid.DelayWord.Five
open Ruler (frame)

def wait (x : Row) (i : Int) (n : Nat) :=
  0<n ∧ armed (frame x n) i ∧ ∀ t,0<t → t<n → ¬armed (frame x t) i

def move (x : Row) (i : Int) (n : Nat) (r : Int) :=
  active x i ∧ wait x i n ∧ active (frame x n) r

def period (j : Nat) := 8*2^j

theorem positive (j : Nat) : 0<period j := Nat.mul_pos (by decide) (Nat.two_pow_pos _)

theorem next_epoch (j m : Nat) : frame (epoch j m) (period j)=epoch j (m+1) := by
  rw [epoch,epoch,period,Nat.mul_succ,Ruler.add]

theorem first_return (j m : Nat) : wait (epoch j m) (tap j) (period j) := by
  refine ⟨positive _,by rw [next_epoch];exact live _ _,?_⟩
  intro t a b w
  rw [epoch,←Ruler.add,timing] at w
  obtain ⟨k,z⟩ := w
  have s : m<k := Nat.lt_of_mul_lt_mul_left (by rw [←z];omega)
  have q := Nat.mul_le_mul_left (8*2^j) s
  rw [Nat.mul_succ] at q
  unfold period at b
  omega

theorem determinate {x : Row} {i j r s : Int} {t u : Nat}
    (h : move x i t r) (g : move x j u s) : i=j ∧ t=u ∧ r=s := by
  obtain rfl := unique h.1 g.1
  have a : t=u := by
    rcases Nat.lt_trichotomy t u with p|p|p
    · exact False.elim (g.2.1.2.2 _ h.2.1.1 p h.2.1.2.1)
    · exact p
    exact False.elim (h.2.1.2.2 _ g.2.1.1 p g.2.1.2.1)
  subst u
  exact ⟨rfl,rfl,unique h.2.2 g.2.2⟩

theorem jump (j m : Nat) :
    ∃ k>j,move (epoch j (2*m+1)) (tap j) (period j) (tap k) := by
  obtain ⟨b,d,h⟩ := split (m+1) (by omega)
  refine ⟨j+1+b,by omega,fires _ _,first_return _ _,?_⟩
  have a : 8*2^j*(2*m+1+1)=8*2^(j+1+b)*(2*d+1) := by
    rw [show 2*m+1+1=2*(m+1) by omega,h,Nat.pow_add,Nat.pow_succ]
    simp only [Nat.mul_assoc]
  rw [next_epoch,epoch,a]
  exact fires _ _

theorem tap_inj {j k : Nat} (h : tap j=tap k) : j=k := by
  rcases Nat.lt_trichotomy j k with a|a|a
  · have := rays.earlier a;omega
  · exact a
  have := rays.earlier a;omega

theorem branch (t j : Nat) (h : active (frame seed t) (tap j)) :
    ∃ k>j,move (frame seed t) (tap j) (period j) (tap k) := by
  obtain ⟨b,m,d,rfl⟩ := (active_iff t _).mp h
  obtain rfl := tap_inj d
  exact jump _ _

def polarity (j : Nat) := Ladder.sign seed 8 tap j 0

/-- The currently generated bit selects the adjacent level or a skip. -/
theorem selector (j m : Nat) :
    let x := epoch j (2*m+1)
    active (frame x (period j)) (tap (j+1)) ↔ x (tap (j+1))=polarity j := by
  have g := fires j m
  have h := signal j (2*m+1)
  have b := h.2.2.mpr g.2.2
  have q := h.2.1
  rw [g.2.2] at q
  dsimp only
  rw [next_epoch,active,q,polarity]
  have f : ∀ a b : Bool,(a ^^ true ^^ b)=true ↔ a=b := by decide
  rw [f]
  exact ⟨fun u => u.2.2,fun u => ⟨b,by have := (depth (j+1)).2;omega,u⟩⟩

theorem higher {x y : Row} {i : Int} (l : i< -1) (h : ∀ j>i,y j=x j) :
    armed y i ↔ armed x i := by
  simp only [armed,mark,h _ (show i< -1 from l),h 0 (by omega),h 1 (by omega)]
  exact and_congr_right fun _ =>
    ⟨fun u r a b => (h r a).symm.trans (u r a b),fun u r a b => (h r a).trans (u r a b)⟩

theorem revised {x y : Row} {i : Int} {n : Nat} (l : i< -1) (h : ∀ j>i,y j=x j)
    (w : wait x i n) : wait y i n := by
  have e (t : Nat) : armed (frame y t) i ↔ armed (frame x t) i :=
    higher l (fun _ a => Ruler.same (a:=i+1) (fun _ b => h _ (by omega)) _ _ (by omega))
  exact ⟨w.1,(e n).mpr w.2.1,fun t a b u => w.2.2 t a b ((e t).mp u)⟩

/-- A counterfactual edit at one *current* site changes the physical
destination to that site, for any position strictly in the skipped gap. -/
theorem redirect {x : Row} {i r : Int} {n : Nat} (g : move x i n r)
    (q : Int) (a : r<q) (b : q<i) : move (Receiver.flip x q) i n q := by
  let y := Receiver.flip x q
  have h : Rightmost y x q := by
    constructor
    · simp [y,Receiver.flip]
    intro j l
    unfold y
    rw [Receiver.flip,if_neg (by omega)]
  have f := Ruler.front h n
  have l := g.1.2.1
  have u (j : Int) (p : i<j) : y j=x j := h.2 _ (by omega)
  have e : armed (frame x n) q := ⟨g.2.2.1.1,fun j d => g.2.2.1.2 j (by omega)⟩
  have z : frame x n q=false := g.2.2.1.2 _ a (by omega)
  have t : frame y n q=true := by
    have d := f.1
    rw [z] at d
    exact (show ∀ c : Bool,c≠false → c=true by decide) _ d
  exact ⟨⟨(higher l u).mpr g.1.1,l,(h.2 i b).trans g.1.2.2⟩,revised l u g.2.1,
    (higher (by omega) f.2).mpr e,by omega,t⟩

end Rule30.Grid.DelayWord.Five
