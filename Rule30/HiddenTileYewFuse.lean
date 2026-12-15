import Rule30.HiddenTileYewWave

/-! The new generated bit reaches a stored bit. Just one physical
cell computes their XOR up to a polarity depending on the address. -/
namespace Rule30.HiddenTile.Yew
open Routing.Op (LeftEq)
open Elm (length payload)
open Ruler (frame)

def active (i : Int) :=
  if (-i)%2=0 then 0 else if (-i)%4=1 then 3 else 7
def reach (i : Int) := ((-i+↑(active i))/2).toNat
def reverse (i : Int) := decide ((-i)%4=3)
def Stored (x : Row) (i : Int) (v : Bool) :=
  x i=v ∧ ∀j,i<j → j<0 → x j=false

variable {x : Row} {v b : Bool} {i : Int}

private theorem base (h : i< -32) (g : LeftEq x blank)
    (p : Strip x 0 (length b) (payload b)) :
    frame x (reach i) i=(b ^^ reverse i) := by
  have l : 6≤reach i := by unfold reach active;split <;> (try split) <;> omega
  have u : active i<8 := by unfold active;split <;> (try split) <;> omega
  have w : i+↑(reach i)=↑(active i)-↑(reach i) := by
    unfold reach active;split <;> (try split) <;> omega
  rw [frame,w,launched g p l _ u]
  by_cases a : (-i)%2=0
  · rw [active,if_pos a,reverse,decide_eq_false (by omega),wave]
    split <;> cases b <;> decide
  by_cases d : (-i)%4=1
  · have e : reach i%2=0 := by rw [reach,active,if_neg a,if_pos d];omega
    rw [active,if_neg a,if_pos d,reverse,decide_eq_false (by omega),wave,if_pos e]
    cases b <;> decide
  have e : reach i%2≠0 := by rw [reach,active,if_neg a,if_neg d];omega
  rw [active,if_neg a,if_neg d,reverse,decide_eq_true (by omega),wave,if_neg e]
  cases b <;> decide

theorem Stored.xor (g : Stored x i v) (h : i< -32)
    (p : Strip x 0 (length b) (payload b)) :
    frame x (reach i) i=(v ^^ b ^^ reverse i) := by
  let z := graft x blank
  have l : LeftEq z blank := fun j a => if_pos a
  have q : Strip z 0 (length b) (payload b) := by
    intro j a
    rw [show z (0+↑j)=x (0+↑j) by exact if_neg (by omega)]
    exact p j a
  have e := base h l q
  have c (j : Int) (a : i<j) : x j=z j := by
    unfold z graft
    split
    · exact g.2 j a (by assumption)
    rfl
  cases v
  · have d : ∀j≥i,x j=z j := by
      intro j a
      by_cases v : j=i
      · rw [v,g.1,l _ (by omega)];rfl
      exact c _ (by omega)
    rw [Ruler.same d _ _ (by omega),e,Bool.false_xor]
  have d : Rightmost x z i := by
    refine ⟨?_,c⟩
    rw [g.1,l _ (by omega)]
    simp [blank]
  have f := (Ruler.front d (reach i)).1
  rw [e] at f
  exact (by decide : ∀a b c : Bool,a≠(b ^^ c) → a=(true ^^ b ^^ c)) _ _ _ f

end Rule30.HiddenTile.Yew
