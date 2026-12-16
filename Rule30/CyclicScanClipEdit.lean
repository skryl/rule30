import Rule30.CyclicScanClipContact

/-! Replacing the generated second appendant bit at site zero, tick ten, routes that bit alone into the committed state. No side information, timing choice or other edit is required. -/
namespace Rule30.CyclicScan.Clip
open ForwardLoom.Braid
open Twin (Bits Update after)
open Routing (Op)
open Routing.Op (LeftEq Pins readied)
open Packet (Has evolve agree)
open Plan.Packed (join pack pack_lt pack_bit)
set_option Elab.async false

def assign (x : Row) (u : Bool) := edit (run x 10) 0 u
def deliver (x : Row) (u : Bool) := after (assign x u) 7 (-9)

variable {x y : Row} {z : Bits} {u : Bool}

theorem site (h : ready true x y z) : run x 10 0=(!z.1) := by
  have a := (displayed h).2
  simpa [showWord,letter] using congrArg (fun s => s[1]!) a

theorem unaltered (h : ready true x y z) : assign x (!z.1)=run x 10 := by
  funext j
  by_cases l : 0=j
  · rw [←l,assign,edit,if_pos rfl,site h]
  rw [assign,edit,if_neg l]

theorem base (h : ready true x y z) (u : Bool) : LeftEq (deliver x u) y := by
  intro j l
  rw [←(ordinary h).1 j l,deliver,commit,after,after,view,view,show 17=10+7 by decide,run_add]
  apply light_cone
  intro k _ hi
  rw [assign,edit,if_neg (by omega)]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
theorem toggle : ∀a b : Bool, ∀e : Fin 256,
    let v := evolve (join 1 37 (drive true (a,b)) e.val) 10
    agree 11 (evolve (v ^^^ 2^16) 7) (Trio.stored b a true)=true := by decide +kernel

theorem change (h : ready true x y z) :
    Twin.Station (deliver x z.1) y (z.2,z.1) := by
  refine ⟨base h _,?_⟩
  let d := pack (fun i => x (11+↑i)) 8
  have l : Has x (-26+↑(37:Nat)) 8 d := by
    intro i hi
    simp [d,pack_bit,hi]
  let v := evolve (join 1 37 (drive true z) d) 10
  have r : Has (run x 10) (-16) 25 v := ((setup h).append l).after 10 (by decide)
  have g : Has (assign x z.1) (-16) 25 (v ^^^ 2^16) := by
    intro i hi
    rw [Nat.testBit_xor,Nat.testBit_two_pow,r i hi,assign,edit]
    by_cases t : i=16
    · subst i
      rw [show (-16:Int)+↑(16:Nat)=0 by decide,site h]
      simp
    simp [t,Ne.symm t,show (0:Int)≠ -16+↑i by omega]
  have p := (g.after (m:=11) 7 (by decide)).replace (by decide)
    (toggle z.1 z.2 ⟨d,pack_lt _ _⟩)
  intro i hi
  rw [p i hi,deliver,after,view]
  congr 1 <;> omega

theorem socket (h : ready true x y z) (u : Bool) :
    Twin.Station (deliver x u) y (z.2,u) := by
  by_cases l : u=z.1
  · rw [l];exact change h
  have c : u=(!z.1) := by cases u <;> cases g : z.1 <;> simp_all
  rw [c,deliver,unaltered h,after,←run_add]
  have g := ordinary h
  rw [separate] at g
  exact g

end Rule30.CyclicScan.Clip
