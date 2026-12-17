import Rule30.GridDelayFivePattern

/-!
A finite segment is enough. A period-six stripe becomes all ones,
then clears. The one bit on its western boundary becomes the next
control. It drives an arbitrarily long burst of two-tick gates.
Everything outside the stated strip is unrestricted.
-/
namespace Rule30.Grid.DelayWord.Five
open Ruler (frame)
open HiddenTile (Strip)

theorem white (r : Int) : frame stripe 7 r=true := by
  have h : Strip stripe 0 (6+2*7) 0x4104 := by
    have f : ∀ k : Fin 20, stripe (0+↑k.val)=(0x4104:Nat).testBit k.val := by decide +kernel
    exact fun i l => f ⟨i,l⟩
  have f : ∀ k : Fin 6,(Receiver.evolved 7 0x4104).testBit k.val=true := by decide +kernel
  let n := (r%6).toNat
  have a : n<6 := by unfold n;omega
  have p := ((Receiver.cone h 7) n a).trans (f ⟨n,a⟩)
  have e : atCut stripe r=atCut stripe (0+↑n) := by
    funext i
    unfold atCut stripe
    rw [show (r+i)%6=(0+↑n+i)%6 by unfold n;omega]
  have d := congrArg (fun y => frame y 7 0) e
  simp only [Reservoir.translate,Int.add_zero] at d
  exact d.trans p

theorem erased (r : Int) : frame stripe 8 r=false := by
  rw [show (8:Nat)=7+1 by rfl,HiddenTile.advance,white,white,white]
  rfl

theorem local_burst (x : Row) (i : Int) (n : Nat) (e : ∀ j,i<j → j≤i+4*↑n → x j=false) :
    burst x i n := by
  let r := i+4*↑n+2
  let p := (-2:Int)-4*↑n
  have h : clean (atCut x r) p := by
    intro j a b
    exact e (r+j) (by unfold r p at *;omega) (by unfold r;omega)
  have a := long h n (by unfold p;omega)
  intro k u
  have b := a k u
  dsimp only [operation] at b ⊢
  simp only [←Ruler.add,Reservoir.translate] at b ⊢
  simp only [atCut,show r+p=i by unfold p r;omega,
    show r+(p-1)=i-1 by unfold p r;omega,show r+(p-2)=i-2 by unfold p r;omega,
    show r+(p-3)=i-3 by unfold p r;omega] at b
  exact b

def prepared (x : Row) (i : Int) (n : Nat) :=
  ∀ r,i<r → r≤i+16+4*↑n → x r=stripe r

def fresh (x : Row) (i : Int) (n : Nat) :=
  let d := x i ^^ stripe i
  let y := frame x 7
  let z := frame x 8
  y i=(!d) ∧ z i=d ∧
  (∀ r,i<r → r≤i+2+4*↑n → y r=true) ∧
  (∀ r,i<r → r≤i+4*↑n → z r=false) ∧ burst z i n

theorem action {x : Row} {i : Int} {n : Nat} (h : prepared x i n) : fresh x i n := by
  have q (t : Nat) (a : t≤8) :
      frame x t i=(x i ^^ frame stripe t i ^^ stripe i) := by
    let y := replace stripe i (x i)
    have d : ∀ r>i,y r=stripe r := by
      intro r l
      unfold y
      rw [replace,if_neg (by omega)]
    have f : frame x t i=frame y t i := by
      apply light_cone
      intro r l u
      by_cases z : i=r
      · rw [←z];simp [y,replace]
      exact (h _ (by omega) (by omega)).trans (d r (by omega)).symm
    rw [f,Ladder.toggle d]
    simp [y,replace]
  have v (t : Nat) (r : Int) (l : i<r) (u : r+2*↑t≤i+16+4*↑n) :
      frame x t r=frame stripe t r := by
    apply light_cone
    intro j a b
    exact h _ (by omega) (by omega)
  have p (r : Int) (l : i<r) (u : r≤i+4*↑n) : frame x 8 r=false :=
    (v 8 r l (by omega)).trans (erased _)
  refine ⟨?_,?_,fun r l u => (v 7 r l (by omega)).trans (white _),p,local_burst _ _ _ p⟩
  · rw [q 7 (by decide),white]
    exact (show ∀ a b : Bool,(a ^^ true ^^ b)=(!(a ^^ b)) by decide) _ _
  rw [q 8 (by decide),erased,Bool.xor_false]

/-- One chosen bit controls the burst. No other site needs changing. -/
theorem set_bit {x : Row} {i : Int} {n : Nat} (h : prepared x i n) (d : Bool) :
    let y := replace x i (d ^^ stripe i)
    fresh y i n ∧ frame y 8 i=d := by
  have e : prepared (replace x i (d ^^ stripe i)) i n := by
    intro r l u
    rw [replace,if_neg (by omega)]
    exact h _ l u
  refine ⟨action e,?_⟩
  rw [(action e).2.1,replace,if_pos rfl]
  exact (show ∀ a b : Bool,(a ^^ b ^^ b)=a by decide) _ _

end Rule30.Grid.DelayWord.Five
