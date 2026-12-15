import Rule30.HiddenTileYewSleep

/-! One finite packet reaches either reception date. The initializer
uses just the early date, the requested packet and the stock. -/
namespace Rule30.HiddenTile.Yew
open Rotor.Front.Pair.Compass (stock)
open Ruler (frame)
open Fir (view)
open Elm (wall Sent payload length)

def tone (n u : Nat) :=
  Birch.pair (stock (63+u) (ray n)) (stock (63+u) (ray n+1))
def slot (n : Nat) := ray n+↑(delay n true)
def lines (n : Nat) (y : Row) :=
  Restart.under (tone n) (slot n) (delay n true) (view y (-(slot n+1)))
def fixed (n : Nat) (y : Row) : Row := fun i =>
  if i<ray n then lines n y i else wall i
def Armed (x : Row) (b : Bool) (n w : Nat) (y : Row) :=
  (∀i,ray n-↑w≤i → i<0 → x i=fixed n y i) ∧ Strip x 0 (length b) (payload b)
def dock (x : Row) (n : Nat) (b : Bool) :=
  view (frame x (delay n b)) (ray n+1)

variable {x y : Row} {b : Bool} {w n : Nat}

theorem Clasp.copy {x z : Row} {t d : Nat} {j : Int}
    (h : Clasp x j b t d) (g : ∀i≥j,x i=z i) : Clasp z j b t d := by
  refine ⟨fun u l i => (Ruler.same g _ _ (by omega)).symm.trans (h.1 u l i),?_⟩
  rw [←Ruler.same g _ _ (by omega),←Ruler.same g _ _ (by omega),←Ruler.same g _ _ (by omega)]
  exact h.2

theorem Armed.clasp (g : Armed x b n w y) : Clasp x (ray n) b 63 (delay n b) := by
  let z : Row := fun i => if i<0 then wall i else x i
  have p : Sent z b := by
    refine ⟨fun i l => if_pos l,?_⟩
    intro i l
    rw [show z (0+↑i)=x (0+↑i) by unfold z;rw [if_neg (by omega)]]
    exact g.2 i l
  apply Clasp.copy (channel p n)
  intro i l
  unfold z
  split
  · rw [g.1 i (by omega) (by assumption),fixed,if_neg (by omega)]
  rfl

private theorem store (g : Armed x b n w y) (e : ∀i<ray n,x i=lines n y i) :
    ∀i<ray n,frame x (delay n true) i=y (i-(ray n+1)) := by
  have c (r : Nat) (l : r<delay n true) :
      Strip (frame x (0+r)) (slot n-↑(delay n true)-↑(0:Nat)) 2 (tone n r) := by
    rw [Nat.zero_add,show slot n-↑(delay n true)-↑(0:Nat)=ray n by unfold slot;omega]
    intro i hi
    rw [g.clasp.1 _ (by cases b <;> simp [delay] at * <;> omega) ⟨i,hi⟩]
    dsimp only [tone]
    rcases show i=0 ∨ i=1 by omega with rfl|rfl
    · rw [Int.natCast_zero,Int.add_zero]
      exact (show ∀a b : Bool,a=(Birch.pair a b).testBit 0 by decide) _ _
    rw [Int.natCast_one]
    exact (show ∀a b : Bool,b=(Birch.pair a b).testBit 1 by decide) _ _
  have p := Restart.realized (t:=0) (c:=tone n) (j:=slot n) (d:=delay n true) (y:=view y (-(slot n+1))) (x:=x)
    (fun i l => e i (by unfold slot at *;omega)) c
  intro i l
  rw [frame,←Nat.zero_add (delay n true),p _ (by unfold slot;omega),view,slot,
    show -(ray n+↑(delay n true)+1)+(i+↑(0+delay n true:Nat))=i-(ray n+1) by omega]

theorem Armed.early (g : Armed x b n w y)
    (i : Int) (lo : -1-↑w≤i) (hi : i< -1) : frame x (delay n true) (ray n+1+i)=y i := by
  let z : Row := fun i => if i<ray n then lines n y i else x i
  have a : ∀i≥ray n-↑w,x i=z i := by
    intro j h
    unfold z
    split
    · rw [g.1 _ h (by unfold ray at *;omega),fixed,if_pos (by assumption)]
    rfl
  have e : Armed z b n w y := by
    refine ⟨fun i h q => (a _ h).symm.trans (g.1 _ h q),?_⟩
    intro j h
    rw [←a _ (by unfold ray;omega)]
    exact g.2 _ h
  rw [Ruler.same a _ _ (by omega),store e (fun _ l => if_pos l) _ (by omega),
    show ray n+1+i-(ray n+1)=i by omega]

theorem Armed.contents (g : Armed x b n w y) (l : 2^w ∣ n+3)
    (i : Int) (lo : -1-↑w≤i) (hi : i< -1) : dock x n b i=y i := by
  rw [dock,view,g.clasp.awake l _ (by omega) (by omega),g.early i lo hi]

theorem Armed.arrive (g : Armed x b n w y) :
    dock x n b 0=(!b) ∧ dock x n b (-1)=false ∧ dock x n b 1=true := by
  simp only [dock,view,Int.add_zero,show ray n+1+-1=ray n by omega,
    show ray n+1+1=ray n+2 by omega]
  exact ⟨g.clasp.2.2.1,g.clasp.2.1,g.clasp.2.2.2⟩

end Rule30.HiddenTile.Yew
