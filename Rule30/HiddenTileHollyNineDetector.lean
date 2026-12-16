import Rule30.HiddenTileHollyNineEcho

/-! One fixed spatial word and one fixed single-column word,
each recognized exactly once per marked turn at every phase.
Neither word depends on the command stream or its period. -/
namespace Rule30.HiddenTile.Holly.Home.Nine

open Fir (view)

def signal (j : Int) := if j<0 then low j else (pulse 0).testBit j.toNat
def detector : Detector where
  start := -4964
  pattern := List.ofFn fun i : Fin 4580 => signal (-4180+i.val)
  nonempty := by intro h;have l := congrArg List.length h;rw [List.length_ofFn,List.length_nil] at l;omega

theorem fires (x : Row) :
    detector.fires x ↔ ∀j : Int, -4180≤j → j<400 → x (-784+j)=signal j := by
  simp only [Detector.fires,detector,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
  constructor
  · intro h j l r
    have e := h ⟨(j+4180).toNat,by rw [List.length_ofFn];omega⟩
    dsimp only at e
    rwa [show (-4964:Int)+↑(j+4180).toNat= -784+j by omega,
      show (-4180:Int)+↑(j+4180).toNat=j by omega] at e
  intro h i
  have l := i.isLt
  simp only [List.length_ofFn] at l
  rw [show (-4964:Int)+↑i.val= -784+(-4180+↑i.val) by omega]
  exact h _ (by omega) (by omega)

variable {x y : Row} {i : Phase} {f : Feed} {t : Nat}

theorem confirmed (h : detector.fires (run x t)) : found x t := by
  have w := (fires _).mp h
  let z := fun j => if j<0 then low j else run x t (-784+j)
  have g : Trigger z 0 := by
    constructor
    · intro j l
      exact if_pos l
    intro r l
    dsimp only [z]
    rw [if_neg (by omega),w _ (by omega) (by omega),signal,if_neg (by omega)]
    simp
  intro u l
  have a : run (view (run x t) (-784)) u (-85)=run z u (-85) := by
    apply light_cone
    intro j b _
    rw [view]
    unfold z
    split
    · rw [w _ (by omega) (by omega),signal,if_pos (by assumption)]
    rfl
  rw [Fir.view_run,←run_add,view] at a
  exact a.trans (g.beat u)

theorem emitted {o : Op} (g : Held x (turn o y) i) (e : active o i) :
    detector.fires (run x 952) := by
  have q := (flying g).launching
  rw [e.1,e.2] at q
  have a : start (Recurrent.frame x 5)=view (run x 952) (-784) := by
    have u : Recurrent.frame x 5=view (run x 65) (-30) := by
      funext j
      rw [Recurrent.frame,view]
      congr 1 <;> omega
    funext j
    rw [start,u,Fir.view_run,←run_add,view,view,view]
    congr 1 <;> omega
  rw [fires]
  intro j l u
  change view (run x 952) (-784) j=signal j
  rw [←a,signal]
  split
  · rename_i b
    rw [q.2.1 _ b,arm,if_neg (by unfold rail;omega)]
  have r := q.2.2 j.toNat (by omega)
  rwa [show (0:Int)+↑j.toNat=j by omega] at r

theorem Aligned.detect (g : Aligned x f 0 i) (t : Nat) :
    detector.fires (run x t) ↔ ∃k,t=anchor k ∧ active (f k) (state f 0 i k) := by
  constructor
  · exact fun h => (g.decode t).mp (confirmed h)
  rintro ⟨k,rfl,e⟩
  have h := (g.after k).ready
  rw [Nat.zero_add] at h
  rw [anchor,run_add]
  exact emitted h e

end Rule30.HiddenTile.Holly.Home.Nine
