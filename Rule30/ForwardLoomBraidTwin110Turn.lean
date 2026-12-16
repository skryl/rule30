import Rule30.ForwardLoomBraidTwin110Check

/-! A short instruction maps (A,B) to (B,A AND B) or (B,A NAND B).
A long instruction accepts its last input at tick 20, six sites west.
The two output cells are exactly the next station's two input cells. -/
namespace Rule30.ForwardLoom.Braid.Twin110
open Routing (Op)
open Routing.Op (LeftEq readied)
open Packet (Has)
open Plan.Packed (pack pack_lt pack_bit)
open Chain110 (middle Active inject rewrite)

def viaC (x : Row) (w : Bool) := view (run (edit (run x 7) 4 w) 12) (-9)
def pins (x : Row) (s : Data) := edit (edit x 11 s.1) 7 s.2

variable {x y : Row} {s : Data} {c : Bool} {m : Mode}

theorem Holds.read (h : Holds x s) : (x 11,x 7)=s := by
  have g : ∀a b : Bool,((stored (a,b)).testBit 11,(stored (a,b)).testBit 7)=(a,b) :=
    by decide +kernel
  exact (Prod.ext (h 11 (by decide)).symm (h 7 (by decide)).symm).trans (g s.1 s.2)

theorem Holds.set (h : Holds x s) (t : Data) : Holds (pins x t) t := by
  have g : ∀a b u v : Bool,rewrite (rewrite (stored (a,b)) 11 u) 7 v=stored (u,v) :=
    by decide +kernel
  have z := inject (i:=7) (inject (i:=11) h t.1) t.2
  rw [show rewrite (rewrite (stored s) 11 t.1) 7 t.2=stored t from g _ _ _ _] at z
  exact z

theorem short {b : Bool} (l : LeftEq x ((mix b).load y)) (h : Holds x s) :
    let z := view (run x 16) (-8)
    LeftEq z y ∧ Holds z (shift b s) := by
  obtain ⟨cmd,k⟩ := readied (safeMix b) l
  have eq : (mix b).turn x=view (run x 16) (-8) := by
    funext i
    change run x 16 (i+16-24)=run x 16 (-8+i)
    congr 1
    omega
  dsimp only
  rw [←eq]
  exact ⟨k,Relay.act (k:=8) cmd h (by change 12+2*16≤24+(12+8);decide)
    (mixTable b s.1 s.2)⟩

theorem admit (l : LeftEq x ((middle true).load y)) (h : Holds x s) :
    let z := view (run x 13) (-10)
    LeftEq z y ∧ Active z s.1 s.2 := by
  obtain ⟨cmd,k⟩ := readied (Chain110.safeMiddle true) l
  have eq : (middle true).turn x=view (run x 13) (-10) := by
    funext i
    change run x 13 (i+13-23)=run x 13 (-10+i)
    congr 1
    omega
  dsimp only
  rw [←eq]
  exact ⟨k,Relay.act (k:=6) cmd h (by change 15+2*13≤23+(12+6);decide)
    (middleTable s.1 s.2)⟩

theorem lastWest (l : LeftEq x ((last m c).load y)) (w : Bool) :
    LeftEq (viaC x w) y := by
  have h := (readied (safeLast m c) l).2
  intro i u
  rw [←h _ u,viaC,view]
  change _=run x 19 (i+19-28)
  rw [show i+19-28= -9+i by omega,show 19=7+12 by decide,run_add]
  apply light_cone
  intro j _ t
  rw [edit,if_neg (by omega)]

theorem finish (l : LeftEq x ((last m c).load y)) (h : Active x s.1 s.2) (w : Bool) :
    run x 7 4=c ∧ LeftEq (viaC x w) y ∧ Holds (viaC x w) (turn m s w) := by
  let tail (i : Nat) := x (0+↑(15:Nat)+i)
  have more := Packet.Has.append h (show Has x (0+↑(15:Nat)) 7 (pack tail 7) by
    intro i g
    simp only [tail,pack_bit,g,decide_true,Bool.true_and])
  have cmd : Has x (-28) 28 (last m c).bits := (readied (safeLast m c) l).1
  have r := (cmd.append more).after 7 (m:=36) (by decide)
  obtain ⟨i,k⟩ := lastTable m.merge m.invert s.1 s.2 c ⟨pack tail 7,pack_lt _ _⟩
  have u := ((inject (i:=25) r w).after 12 (m:=12) (by decide)).replace (by decide) (k w)
  refine ⟨(r 25 (by decide)).symm.trans i,lastWest l w,?_⟩
  intro j g
  rw [u j g,viaC,view]
  rw [Int.zero_add]
  rfl

end Rule30.ForwardLoom.Braid.Twin110
