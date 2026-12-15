import Rule30.HiddenTileHollySerialCode

/-! A final missing high. Earlier turns may use all eight states,
including the marked state. The next reset rules out every
intermediate match to either complete word. -/
namespace Rule30.HiddenTile.Holly.Home.Serial

open Fir (view)

def finalWord (x : Row) (t : Nat) :=
  ∀u,u<69475 → run x (t+u) sensor=Home.beat 0 u

def finalDetector : Detector where
  start := -70324
  pattern := List.ofFn fun i : Fin 69842 => signal (-69534+i.val)
  nonempty := by intro h;have l := congrArg List.length h;rw [List.length_ofFn,List.length_nil] at l;omega

variable {x : Row} {ms : Codebook} {i : Value} {t : Nat}

theorem Loaded.finalVertical (g : Loaded x ms i) (t : Nat) :
    finalWord x t ↔ t=anchor ms.length ∧ eval ms i=4 := by
  constructor
  · intro h
    obtain ⟨k,l,rfl,w⟩ := (g.vertical t).mp (fun u a => h _ (by omega))
    have a : k=ms.length := by
      apply Decidable.byContradiction
      intro q
      have b := (g.after (k:=k+1) (by omega)).blank
      rw [orbit,←run_add,show period*(k+1)+902=anchor k+69474 by unfold anchor period;omega] at b
      rw [h _ (by decide),show Home.beat 0 69474=true by decide] at b
      contradiction
    rw [a,value,List.take_length] at w
    exact ⟨by rw [a],w⟩
  rintro ⟨rfl,w⟩ u _
  rw [g.terminal,w]
  rfl

theorem firesFinal (x : Row) :
    finalDetector.fires x ↔ ∀j : Int, -69534≤j → j<308 → x (-790+j)=signal j := by
  simp only [Detector.fires,finalDetector,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
  constructor
  · intro h j l r
    have e := h ⟨(j+69534).toNat,by rw [List.length_ofFn];omega⟩
    dsimp only at e
    rwa [show (-70324:Int)+↑(j+69534).toNat= -790+j by omega,
      show (-69534:Int)+↑(j+69534).toNat=j by omega] at e
  intro h i
  have l := i.isLt
  simp only [List.length_ofFn] at l
  rw [show (-70324:Int)+↑i.val= -790+(-69534+↑i.val) by omega]
  exact h _ (by omega) (by omega)

theorem finalConfirmed (h : finalDetector.fires (run x t)) : finalWord x t := by
  have w := (firesFinal _).mp h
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

theorem Loaded.finalSpatial (g : Loaded x ms i) (t : Nat) :
    finalDetector.fires (run x t) ↔ t=anchor ms.length ∧ eval ms i=4 := by
  constructor
  · exact fun h => (g.finalVertical t).mp (finalConfirmed h)
  rintro ⟨rfl,e⟩
  have q : Trigger (start (orbit x ms.length)) 0 := by
    have u := g.last
    rw [e] at u
    exact u
  rw [anchor,run_add,firesFinal]
  intro j _ u
  change start (orbit x ms.length) j=signal j
  rw [signal]
  split
  · exact q.1 _ (by assumption)
  have a := q.2 j.toNat (by omega)
  rwa [show (0:Int)+↑j.toNat=j by omega] at a

end Rule30.HiddenTile.Holly.Home.Serial
