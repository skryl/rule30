import Rule30.WatchHeadRouteLive

/-!
The left edge of the isolated source is eventually periodic on its
first fifteen cells. The two phase choices can be distinguished on
every ray within seven ticks of contact. This supplies a literal
early output for the long-return gate.
-/
namespace Rule30.HeadRoute
open Ruler (frame)
open HeadContact (single)
open Packet (Has evolve agree)
open Plan.Packed (join)

private def edgeTable : Nat → Nat
  | 0 => 0x0001
  | 1 => 0x0007
  | 2 => 0x0013
  | 3 => 0x007b
  | 4 => 0x0113
  | 5 => 0x077b
  | 6 => 0x1213
  | 7 => 0x7e7b
  | 8 => 0x0713
  | 9 => 0x137b
  | 10 => 0x7a13
  | 11 => 0x167b
  | 12 => 0x6713
  | 13 => 0x737b
  | 14 => 0x3a13
  | _ => 0x167b

def edge (t : Nat) := edgeTable (if t<12 then t else 12+t%4)

private theorem advance (t : Nat) :
    agree 15 (evolve (join 1 2 0 (edge t)) 1) (edge (t+1))=true := by
  have tab : ∀ i : Fin 16,
      agree 15 (evolve (join 1 2 0 (edge i.val)) 1) (edge (i.val+1))=true := by
    decide +kernel
  by_cases h : t<12
  · exact tab ⟨t,by omega⟩
  have g := tab ⟨12+t%4,by omega⟩
  change agree 15 (evolve (join 1 2 0 (edge (12+t%4))) 1) (edge (12+t%4+1))=true at g
  simpa (disch := omega) only [edge,if_neg,show (12+t%4)%4=t%4 by omega,
    show (12+t%4+1)%4=(t+1)%4 by omega] using g

/-- Low bits counted from the actual left edge, with no padding
assumption on the right of the retained block. -/
theorem profile (t : Nat) : Has (run single.seed t) (-↑t) 15 (edge t) := by
  induction t with
  | zero =>
    intro i hi
    have z : ∀ i : Fin 15,
        (edge 0).testBit i.val=single.seed (-↑(0:Nat)+↑i.val) := by decide +kernel
    exact z ⟨i,hi⟩
  | succ t ih =>
    have z : Has (run single.seed t) (-↑t-2) 2 0 := by
      intro i hi
      rw [(single.start.after t).2 _ (by rw [show single.site=0 by rfl];omega)]
      simp
    rw [←show -↑t-2+↑(2:Nat)= -↑t by omega] at ih
    have u := ((z.append ih).after 1 (m:=15) (by decide)).replace (Nat.le_refl _) (advance t)
    rwa [←run_add,show -↑t-2+↑(1:Nat)= -↑(t+1:Nat) by omega] at u

theorem profile_bit (t k : Nat) (h : k<15) :
    frame single.seed t (-2*↑t+↑k)=(edge t).testBit k := by
  rw [profile _ _ h,frame,show -2*↑t+↑k+↑t= -↑t+↑k by omega]

/-- A short write time relative to a launch at distance d. -/
def writeAt (d : Nat) := d/2 +
  (if d%8=0 then 7 else if d%8=4 then 6 else if d%4=1 then 2 else 3)

theorem short (d : Nat) :
    (d+1)/2≤writeAt d ∧ writeAt d≤(d+1)/2+7 ∧ 2*writeAt d-d<15 := by
  unfold writeAt
  repeat first | omega | split

private theorem phase (t s : Nat) (a : 12≤t) (b : 12≤s) (e : t%4=s%4) :
    edge t=edge s := by
  rw [edge,edge,if_neg (by omega),if_neg (by omega),e]

private theorem mark (d : Nat) (pos : 0<d) :
    let t := writeAt d
    let k := 2*t-d
    (edge t).testBit k=false ∧ (edge (t+1)).testBit k=true := by
  have tab : ∀ u : Fin 32, 0<u.val →
      let t := writeAt u.val
      let k := 2*t-u.val
      (edge t).testBit k=false ∧ (edge (t+1)).testBit k=true := by
    decide +kernel
  by_cases h : d<24
  · exact tab ⟨d,by omega⟩ pos
  let r := 24+d%8
  have eq : writeAt d=d/2 + (writeAt r-r/2) := by
    unfold writeAt
    rw [show d%8=r%8 by unfold r;omega,show d%4=r%4 by unfold r;omega,
      Nat.add_sub_cancel_left]
  have u := (short r).1
  have l : 12≤writeAt d := by have := (short d).1;omega
  have k : 12≤writeAt r := by unfold r at *;omega
  have z : writeAt d%4=writeAt r%4 := by unfold r at *;omega
  dsimp only
  rw [phase _ _ l k z,phase (writeAt d+1) (writeAt r+1) (by omega) (by omega) (by omega),
    show 2*writeAt d-d=2*writeAt r-r by unfold r at *;omega]
  exact tab ⟨r,by unfold r;omega⟩ (by change 0<r;omega)

/-- At the same short delay for all four controls the two phases
produce 0 and 1 respectively on this ray. -/
theorem early (a b : Bool) (d : Nat) (pos : 0<d) :
    frame (command a b) (writeAt d) (-↑d)=(a && b) := by
  let t := writeAt d
  let k := 2*t-d
  have u := (short d).1
  have k15 : k<15 := (short d).2.2
  have eq : -↑d=(-2:Int)*↑t+↑k := by unfold k t;omega
  obtain ⟨v,w⟩ := mark d pos
  cases p : (a && b)
  · rw [inactive p _ _ (by omega),eq,profile_bit _ _ k15]
    exact v
  have e := Bool.and_eq_true_iff.mp p
  rw [e.1,e.2,active,show -↑d-2= -2*↑(t+1:Nat)+↑k by omega,profile_bit _ _ k15]
  exact w

end Rule30.HeadRoute
