import Rule30.HiddenTileHollySync

/-! One fixed spatial word and one fixed single-column word,
each recognized exactly once per marked turn at every phase.
Neither word depends on the command stream or its period. -/
namespace Rule30.HiddenTile.Holly.Home

open Fir (view)

def signal (j : Int) := if j<0 then low j else (pulse 0).testBit j.toNat
def detector : Detector where
  start := -18929
  pattern := List.ofFn fun i : Fin 18447 => signal (-18139+i.val)
  nonempty := by intro h;have l := congrArg List.length h;rw [List.length_ofFn,List.length_nil] at l;omega

theorem fires (x : Row) :
    detector.fires x ↔ ∀j : Int, -18139≤j → j<308 → x (-790+j)=signal j := by
  simp only [Detector.fires,detector,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
  constructor
  · intro h j l r
    have e := h ⟨(j+18139).toNat,by rw [List.length_ofFn];omega⟩
    dsimp only at e
    rwa [show (-18929:Int)+↑(j+18139).toNat= -790+j by omega,
      show (-18139:Int)+↑(j+18139).toNat=j by omega] at e
  intro h i
  have l := i.isLt
  simp only [List.length_ofFn] at l
  rw [show (-18929:Int)+↑i.val= -790+(-18139+↑i.val) by omega]
  exact h _ (by omega) (by omega)

variable {x y : Row} {i : Value} {f : Feed} {m : Map} {t : Nat}

theorem confirmed (h : detector.fires (run x t)) : found x t := by
  have w := (fires _).mp h
  let z := fun j => if j<0 then low j else run x t (-790+j)
  have g : Trigger z 0 := by
    constructor
    · intro j l
      exact if_pos l
    intro r l
    dsimp only [z]
    rw [if_neg (by omega),w _ (by omega) (by omega),signal,if_neg (by omega)]
    simp
  intro u l
  have a : run (view (run x t) (-790)) u (-60)=run z u (-60) := by
    apply light_cone
    intro j b _
    rw [view]
    unfold z
    split
    · rw [w _ (by omega) (by omega),signal,if_pos (by assumption)]
    rfl
  rw [Fir.view_run,←run_add,view] at a
  exact a.trans (g.beat u)

theorem Cycle.shows (g : Cycle x 4 m y) : detector.fires (run x 965) := by
  have q : Launched (start x) 5752 0 (tail m y) := g.signal
  rw [fires]
  intro j l u
  change start x j=Home.signal j
  rw [Home.signal]
  split
  · rename_i b
    rw [q.2.1 _ b,arm,if_neg (by unfold rail;omega)]
  have a := q.2.2 j.toNat (by omega)
  rwa [show (0:Int)+↑j.toNat=j by omega] at a

theorem Aligned.detect (g : Aligned x f 0 i) (t : Nat) :
    detector.fires (run x t) ↔ ∃k,t=anchor k ∧ state f 0 i k=4 := by
  constructor
  · exact fun h => (g.decode t).mp (confirmed h)
  rintro ⟨k,rfl,e⟩
  have h := g.stage k
  rw [e] at h
  rw [anchor,run_add]
  exact h.shows

namespace Queue

open Ivy.Fifo (line)
open CTS (Program)

variable {p : Program} {w : List Bool}

theorem Loaded.vertical (g : Loaded x p w) (a : Fits p w) (t : Nat) :
    found x t ↔ ∃k,t=anchor k ∧ line p w k=[] := by
  rw [Aligned.decode g]
  apply exists_congr
  intro k
  rw [stateAt a,(a k).empty]

theorem Loaded.spatial (g : Loaded x p w) (a : Fits p w) (t : Nat) :
    detector.fires (run x t) ↔ ∃k,t=anchor k ∧ line p w k=[] := by
  rw [Aligned.detect g]
  apply exists_congr
  intro k
  rw [stateAt a,(a k).empty]

theorem fixedProgram (p : Program) :
    ∃e : Encoding,(∀w,Loaded (e.row w) p w) ∧ ∀w,Fits p w →
      (Halts CTS.next CTS.halted (CTS.initial p w) ↔ detector.eventually (e.row w)) ∧
      ∀t,found (e.row w) t ↔ detector.fires (run (e.row w) t) := by
  obtain ⟨e,q⟩ := installation p
  refine ⟨e,q,fun w a => ⟨?_,fun t => ?_⟩⟩
  · constructor
    · rintro ⟨k,h⟩
      exact ⟨anchor k,((q w).spatial a _).mpr ⟨k,rfl,h⟩⟩
    rintro ⟨t,h⟩
    obtain ⟨k,_,b⟩ := ((q w).spatial a t).mp h
    exact ⟨k,b⟩
  rw [(q w).spatial a,(q w).vertical a]

end Queue
end Rule30.HiddenTile.Holly.Home
