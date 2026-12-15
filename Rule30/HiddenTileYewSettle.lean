import Rule30.HiddenTileYewGround

/-! Why the dormant row is never globally periodic. Far enough
west it produces blank material after a finite time, while the
postulated upper stock always has at least one occupied cell. -/
namespace Rule30.HiddenTile.Yew
open Difference.Pivot.Port (Card)
open Ruler (frame)
open Fir (view)

def early : List Bool → Nat
  | [] => 12965
  | _::cs => ticks (loc cs) true+early cs
def Clear (x : Row) (t : Nat) := ∀i : Int,i≤ -2*↑t-2 → frame x t i=false

variable {x y : Row} {q : Card} {b : Bool} {cs : List Bool} {t : Nat}

theorem early.small (cs : List Bool) : early cs≤size cs.length := by
  induction cs with
  | nil => rw [early,List.length_nil,size];decide
  | cons b cs ih =>
    rw [early,List.length_cons,size]
    unfold width ticks delay loc reserve
    simp only [if_pos]
    omega

theorem Clear.below (g : Clear x t) (h : ∀i< -1,y i=x i) : Clear y t := by
  intro i l
  rw [←g _ l,frame,frame]
  exact light_cone (fun j _ u => h j (by omega))

theorem ground.restore (q : Card) (b : Bool) (cs : List Bool) (i : Int) (l : i< -1) :
    pass (ground q (b::cs)) (loc cs) true i=ground q cs i := by
  let y := ground q (b::cs)
  have g : Entry y (y 0) (stamp b) (fixed (loc cs) (ground q cs)) :=
    ⟨rfl,fun _ _ => rfl⟩
  have h := g.emits
  rw [stamp.use] at h
  have a : Armed (outlet y) b (loc cs) (-i).toNat (ground q cs) :=
    ⟨fun j _ hj => h.1 j hj,h.2⟩
  exact a.early i (by omega) l

theorem ground.clears (q : Card) (cs : List Bool) : Clear (ground q cs) (early cs) := by
  induction cs with
  | nil =>
    have g : Entry (ground q []) (ground q [] 0) q blank :=
      ⟨rfl,fun _ _ => rfl⟩
    intro i l
    rw [early] at l ⊢
    have a := g.emits.1 (i+21660) (by omega)
    rw [outlet,view,show -8695+(i+21660)=i+↑(12965:Nat) by omega] at a
    exact a
  | cons b cs ih =>
    have a := ih.below (ground.restore q b cs)
    intro i l
    rw [early] at l ⊢
    let n := loc cs
    have e : stride n≤2*ticks n true := by simp [stride,ticks,delay];omega
    have g := a (i+↑(stride n)) (by change i≤ -2*↑(ticks n true+Yew.early cs:Nat)-2 at l;omega)
    rw [rays,←shift,view,←Ruler.add] at g
    rwa [show -↑(stride (loc cs))+(i+↑(stride n))=i by unfold n;omega] at g

theorem ground.clear (q : Card) (cs : List Bool) : Clear (closed (ground q cs)) (early cs) :=
  (ground.clears q cs).below (fun _ l => if_pos l)

end Rule30.HiddenTile.Yew
