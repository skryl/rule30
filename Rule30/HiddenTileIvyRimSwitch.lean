import Rule30.HiddenTileIvyRimLead

/-! Changing exactly the eastern neighbor at the first live touch
switches the moving packet to the other high trajectory in nine ticks. -/
namespace Rule30.HiddenTile.Ivy.Rim
open Ruler (frame)
open Packet (Has evolve)
open Rotor.Front.Pair.Compass (stock Lane)

def switched (x : Row) := Mast.flip (frame x 68) (-71)
def resumed (x : Row) := frame (switched x) 9
def changed := (evolve (packed 3) 68) ^^^ 2^329

variable {x y : Row} {u : Nat} {j : Int}

set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
set_option exponentiation.threshold 400

private theorem picture : ∀r : Fin 13,
    (evolve changed 9).testBit (311+r.val)=
      (if -89+(↑r.val:Int)= -78 then false else stock 163 (-89+r.val)) := by decide +kernel

private theorem center : ∀r : Fin 9, (evolve changed r.val).testBit (328-r.val)=
    earlyBit 3 (68+r.val) 0 := by decide +kernel

theorem sameSwitch (h : ∀j,rail 16999-2≤j → x j=y j)
    (j : Int) (l : rail 16999-2≤j) : switched x j=switched y j := by
  rw [switched,switched,Mast.flip,Mast.flip,Ruler.same h _ _ l]

theorem sameResume (h : ∀j,rail 16999-2≤j → x j=y j) :
    ∀j,rail 16999-2≤j → resumed x j=resumed y j :=
  Ruler.same (sameSwitch h) 9

theorem bits (g : Trigger x 3) : Has (switched x) (-400) 444 changed := by
  intro i l
  have q := g.raw.after (m:=444) 68 (by decide) i l
  rw [changed,Nat.testBit_xor,Nat.testBit_two_pow,switched,Mast.flip,frame,
    show (-400:Int)+↑i+↑(68:Nat)= -400+↑(68:Nat)+↑i by omega,←q]
  by_cases a : i=329
  · rw [if_pos (by omega),decide_eq_true (by omega),Bool.xor_true]
  rw [if_neg (by omega),decide_eq_false (by omega),Bool.xor_false]

theorem unchanged (x : Row) (l : j< -89) : resumed x j=frame x 77 j := by
  rw [resumed,show 77=68+9 by decide,Ruler.add,frame,frame]
  exact light_cone (fun k _ u => if_neg (by omega))

theorem edge (g : Trigger x 3) (l : j≤ -77) :
    resumed x j=(if j= -78 then false else stock 163 j) := by
  by_cases a : j< -89
  · have p := Ash.corridor g.begins (r:=21) (i:=j) (by
      change j+↑(21:Nat)≤ -49-3+1+↑(21/10:Nat)
      omega)
    rw [unchanged _ a,if_neg (by omega)]
    rw [←Ruler.add] at p
    exact p
  let r := (j+89).toNat
  have v := picture ⟨r,by unfold r;omega⟩
  dsimp only at v
  have p := (bits g).after (m:=426) 9 (by decide) (311+r) (by unfold r;omega)
  rw [resumed,frame,show j+↑(9:Nat)= -400+↑(9:Nat)+↑(311+r:Nat) by unfold r;omega,
    ←p,v,show (-89:Int)+↑r=j by unfold r;omega]

theorem lane (g : Trigger x 3) : Lane .right (resumed x) 163 (-81) := by
  refine ⟨by unfold Rotor.Front.Pair.Compass.Aligned;decide,⟨?_,0,by decide,fun _ l => False.elim (Nat.not_lt_zero _ l)⟩,?_⟩
  · intro r l
    change r<5 at l
    rw [edge g (by omega)]
    rcases (show r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 by omega) with rfl|rfl|rfl|rfl|rfl <;> decide
  intro k h
  rw [edge g (by omega),if_neg (by omega),Bool.false_and,Bool.xor_false]

theorem during (g : Corridor x 16999 3) (a : u<9) :
    frame (switched x) u (-72-↑u)=run x (68+u) (-4) := by
  obtain ⟨n,w,h,e⟩ := g
  have q := (bits h).after (m:=426) u (by omega) (328-u) (by omega)
  rw [←show (-4:Int)+↑(0:Nat)= -4 by decide,
    read (show Corridor x 16999 3 from ⟨n,w,h,e⟩) (by omega) (by decide),
    Ruler.same (sameSwitch e) _ _ (by unfold rail;omega),frame,
    show (-72:Int)-↑u+↑u= -400+↑u+↑(328-u:Nat) by omega,←q]
  exact center ⟨u,a⟩

end Rule30.HiddenTile.Ivy.Rim
