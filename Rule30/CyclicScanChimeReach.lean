import Rule30.CyclicScanChimeLanding

/-! Follow the last long piece on a tie. During its first six ticks the eastern end of the full observation cone can overlap the active piece, but all nine actual samples are in the following idle middle piece. -/
namespace Rule30.CyclicScan.Chime
open HiddenTile HiddenTile.Pace HiddenTile.Pace.Piece
open Ruler (frame)
set_option Elab.async false

open Difference (Calibrated stop)
open Balance (blanks)
variable {x : Row} {k t : Nat} {w : List Bool}

theorem curve : ∀u : Fin 6, ¬∀i : Fin 9,
    (body middle (15+(u.val+i.val))).testBit (75-(u.val+i.val))=signal i.val := by
  decide +kernel

theorem longEdge {j : Int} (h : Hot x j (long::blanks 10)) (l : t<87) :
    ¬hit (frame x t) (j-113-↑t) := by
  by_cases a : 6≤t
  · have b := (h.strip t (by change _≤87;omega)).1
    apply exclude b _ _ (by rw [show span long=102 by rfl];omega)
    rw [(Balance.plain 10).1,show span long=102 by rfl];omega
  intro p
  apply curve ⟨t,by omega⟩
  intro i
  have v := i.isLt
  have b := (h.strip (t+i.val) (by change _≤87;omega)).1
  have u : Strip (frame x (t+i.val)) (j-102-78) 78 (body middle (15+(t+i.val))) := b.1
  have z := p i
  rw [←Ruler.add,show j-113-↑t+8-↑i.val=j-102-78+↑(75-(t+i.val):Nat) by omega,
    u _ (by omega)] at z
  exact z

theorem tiedBefore (e : Calibrated x k w) (h : w.count true=k)
    (a : t<stop k w.length) : ¬seen x t := by
  rw [coordinate]
  let b := Balance.part w (17*k)++(List.replicate 7 short++[long])
  have f : Installed x (Balance.launch k w.length) (b++(long::blanks 10)) := by
    rw [Calibrated,Difference.pathTo,Difference.lead,Difference.bend] at e
    unfold b
    simp only [List.append_assoc,List.cons_append,List.nil_append] at e ⊢
    exact e
  have s := Difference.leadSize k w
  rw [show Difference.lead k w=b++[long] by
    unfold b Difference.lead Difference.bend
    simp only [List.append_assoc,List.cons_append,List.nil_append],
    width_append,ticks_append,show width [long]=102 by rfl,
    show ticks [long]=87 by rfl] at s
  have p : Balance.launch k w.length-↑(width b)+↑(68+ticks b)=101 := by
    unfold Balance.launch Balance.port Balance.time;omega
  by_cases q : t<68+ticks b
  · obtain ⟨j,r,u,c,v,y,_⟩ := Difference.cut f t q
    apply exclude c _ _ (by omega)
    rw [width_append,show width (long::blanks 10)=882 by decide];omega
  by_cases z : t<68+ticks b+87
  · have g := longEdge f.travel (t:=t-(68+ticks b)) (by omega)
    rw [←Ruler.add,Nat.add_sub_of_le (by omega),
      show Balance.launch k w.length-↑(width b)-113-↑(t-(68+ticks b))= -12-↑t by omega] at g
    exact g
  have g := travel f.travel.next (n:=1) (by decide)
    (t:=t-(68+ticks b+87)) (by unfold stop at *;omega)
  rw [show cost long=87 by rfl,show span long=102 by rfl,←Ruler.add,←Ruler.add,←Nat.add_assoc (68+ticks b) 87,
    Nat.add_sub_of_le (by omega),show Balance.launch k w.length-↑(width b)-↑(102:Nat)-
      10*↑(10:Nat)+2*↑(1:Nat)-↑(t-(68+ticks b+87))= -12-↑t by omega] at g
  exact fun z => Nat.one_ne_zero (g.mp z).1

theorem lateBefore (e : Calibrated x k w) (h : k<w.count true)
    (a : t<stop k w.length) : ¬seen x t := by
  rw [coordinate]
  have f : Installed x (Balance.launch k w.length) (Difference.pathTo k w++[]) := by
    rw [List.append_nil];exact e
  have q := Difference.size k w
  obtain ⟨j,p,r,c,b,d,_⟩ := Difference.cut f t (by unfold stop at *;omega)
  rw [List.append_nil] at c
  rw [Difference.place] at b d
  apply exclude c
  · unfold Difference.gate stop at *;omega
  unfold Difference.gate stop at *;omega

end Rule30.CyclicScan.Chime
