import Rule30.HiddenTileBufferSignal

/-! A live input and one ordinary packet give three arrival times.
The resulting last middle piece is sampled at a common tick. -/
namespace Rule30.HiddenTile.Buffer
open Ruler (frame)
open Pace Pace.Piece

def line (b : Bool) := packet b++[middle]
def index (e b : Bool) : Fin 3 := ⟨e.toNat+b.toNat,by cases e <;> cases b <;> decide⟩
def Carry (x : Row) (j : Int) (e b : Bool) := Signal x j e ∧ Cold x j 0 (line b)

variable {x : Row} {j : Int} {e b : Bool} {t : Nat} {bs : List Piece}

theorem Signal.hold (p : Signal x j e) (q : Cold x j 0 bs) (h : t≤wait e) :
    Cold (frame x t) j t bs := by
  induction t with
  | zero => rw [Ruler.origin];exact q
  | succ t ih => exact (ih (by omega)).next (p.1 _ h)

theorem Signal.hot (p : Signal x j e) (q : Cold x j 0 bs) :
    Hot (frame x (wait e)) j bs :=
  ⟨(p.hold q (Nat.le_refl _)).phase_eq (by unfold wait;omega),p.2⟩

theorem tailAt (a : Fin 3) : source a=table middle (68-17*a.val) := by
  rcases a with ⟨i,h⟩
  rcases show i=0 ∨ i=1 ∨ i=2 by omega with r|r|r <;> subst i <;> rfl

theorem Carry.arrive (p : Carry x j e b) : (source (index e b)).On (frame x 782) (j-906) := by
  have f := p.1.hot p.2
  unfold line at f
  have z := f.travel
  rw [←Ruler.add,(sizes b).1,(sizes b).2.1] at z
  let u := 68-17*(index e b).val
  have c := (z.strip u (by change u≤68;unfold u;omega)).2
  have g : wait e+(714+17*b.toNat)+u=782 := by
    unfold wait u index
    cases e <;> cases b <;> decide
  rw [←Ruler.add,g,show j-↑(828:Nat)-↑(span middle)=j-906 by
    change j-↑(828:Nat)-↑(78:Nat)=_;omega] at c
  rw [tailAt]
  exact c

end Rule30.HiddenTile.Buffer
