import Rule30.CyclicScanChimeCold

/-! Sample the entire last middle piece. Its final eight samples come from the regenerated seam. On a tie the seam is two sites further west. -/
namespace Rule30.CyclicScan.Chime
open HiddenTile HiddenTile.Pace HiddenTile.Pace.Piece
open Ruler (frame)
set_option Elab.async false

def header (n u : Nat) := (roll (seam.value 0) u).testBit (8+2*n-u)
def finish (n t : Nat) :=
  if t<68 then (table middle t).low.testBit (76+2*n-t)
  else header n (t-68)

set_option maxHeartbeats 15000000 in
theorem uniform : ∀n : Fin 2, ∀i : Fin seam.count, ∀u : Fin 9,
    8+2*n.val+u.val<seam.width i.val ∧
    (roll (seam.value i.val) u.val).testBit (8+2*n.val-u.val)=header n.val u.val := by
  decide +kernel

set_option maxHeartbeats 4500000 in
theorem window : ∀n : Fin 2, ∀t : Fin 68,
    (∀ i : Fin 9, finish n.val (t.val+i.val)=signal i.val) ↔
      n.val=0 ∧ t.val=67 := by decide +kernel

variable {x : Row} {j : Int} {n t : Nat}

theorem seamRead (q : seam.On x j) (hn : n<2) (l : t<9) :
    frame x t (j+8+2*↑n-↑t)=header n t := by
  obtain ⟨i,h,a⟩ := q
  obtain ⟨u,v⟩ := uniform ⟨n,hn⟩ ⟨i,h⟩ ⟨t,l⟩
  dsimp only at u v
  rw [show j+8+2*↑n-↑t=j+↑(8+2*n-t:Nat) by omega,
      Difference.history a _ _ (by omega),v]

theorem piece (h : Hot x j [middle]) (hn : n<2) (l : t<76) :
    frame x t (j-2+2*↑n-↑t)=finish n t := by
  rw [finish]
  by_cases b : t<68
  · have z := Balance.common b (h.strip t (by change _≤68;omega)).2
    rw [if_pos b,show j-2+2*↑n-↑t=j-↑(span middle)+↑(76+2*n-t:Nat) by
      rw [show span middle=78 by rfl];omega,z _ (by omega)]
  have p := seamRead h.next.2 hn (t:=t-68) (by omega)
  rw [←Ruler.add,show cost middle+(t-68)=t by change 68+(t-68)=t;omega,
    show j-↑(span middle)+8+2*↑n-↑(t-68)=j-2+2*↑n-↑t by
      rw [show span middle=78 by rfl];omega] at p
  rw [if_neg b,p]

theorem terminal (h : Hot x j [middle]) (hn : n<2) (l : t<68) :
    hit (frame x t) (j-10+2*↑n-↑t) ↔ n=0 ∧ t=67 := by
  have a := window ⟨n,hn⟩ ⟨t,l⟩
  dsimp only at a
  rw [←a]
  have b (k : Fin 9) : frame (frame x t) k.val (j-10+2*↑n-↑t+8-↑k.val)=
      finish n (t+k.val) := by
    rw [←Ruler.add,show j-10+2*↑n-↑t+8-↑k.val=j-2+2*↑n-↑(t+k.val) by omega]
    exact piece h hn (by omega)
  simp only [hit,b]

theorem coordinate (x : Row) (t : Nat) :
    seen x t ↔ hit (frame x t) (-12-↑t) := by
  simp only [seen,hit,←Ruler.add]
  constructor <;> intro h k
  · rw [frame,show (-12:Int)-↑t+8-↑k.val+↑(t+k.val)= -4 by omega]
    exact h k
  have p := h k
  rw [frame,show (-12:Int)-↑t+8-↑k.val+↑(t+k.val)= -4 by omega] at p
  exact p

end Rule30.CyclicScan.Chime
