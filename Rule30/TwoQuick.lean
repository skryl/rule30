import Rule30.QuickIslandsEdit
import Rule30.TwoMachine

/-!
A stationary two-counter controller built from the physical one-bit
mixer. A silent slot either holds or complements the stored bit.
The final slot reports zero at physical sites 1 through 5.
-/
namespace Rule30.Two.Quick
open Rule30.Quick.Islands

abbrev Script := List Op
def lane (w : Script) : Plan := fun i => (w[i]?).getD blank
def Ready (w : Script) (b : Bool) (r : Row) := State (rail (lane w) 0) b r

def hold : Op := toggle false
def turn : Op := toggle true
def check : Op := ⟨false,true⟩

theorem tail (o : Op) (w : Script) :
    rail (lane (o::w)) 1=rail (lane w) 0 := by
  have e (n i : Nat) : line (lane (o::w)) (i+1) n=line (lane w) i n := by
    induction n generalizing i with
    | zero => rfl
    | succ n ih =>
      rw [line,line,ih]
      rfl
  funext j
  exact congrFun (e (j+1) 0) j

variable {w : Script} {r : Row} {a b : Bool} {o : Op}

theorem Ready.read (h : Ready w b r) : r 7=b ∧ r 9=b := State.read h

theorem Ready.op (h : Ready (o::w) b r) :
    run r 11 0=(!o.first) ∧ run r 60 7=(b ^^ o.first) ∧
    Ready w (o.next b) (run r 240) ∧
    ∀ t<240,watch.fires (run r t) ↔ o.report b=true ∧ t=77 := by
  obtain ⟨g,p,d⟩ := tick h
  rw [show 0+1=1 by rfl,tail] at g
  exact ⟨arrival h 0,d,g,p⟩

theorem Ready.go (h : Ready (toggle a::w) b r) :
    Silent r 240 ∧ Ready w (b ^^ a) (run r 240) := by
  have y := h.op
  rw [toggle_next] at y
  exact ⟨fun t l f => absurd ((y.2.2.2 t l).mp f).1 (by simp),y.2.2.1⟩

theorem Ready.wait (h : Ready (hold::w) b r) :
    Silent r 240 ∧ Ready w b (run r 240) := by
  have g := Ready.go (a:=false) h
  rwa [Bool.xor_false] at g

theorem Ready.write (h : Ready (turn::w) b r) :
    Silent r 240 ∧ Ready w (!b) (run r 240) := by
  have g := Ready.go (a:=true) h
  rwa [Bool.xor_true] at g

def cut (r : Row) (e : Bool) := if e then flip (run r 60) else run r 60

theorem isolated (r : Row) (j : Int) : cut r true j≠run r 60 j ↔ j=7 := by
  by_cases q : j=7 <;> simp [cut,Rule30.Quick.Islands.flip,q]

theorem Ready.edit (h : Ready (toggle a::w) b r) (e : Bool) :
    Silent (cut r e) 180 ∧ Ready w ((b ^^ a) ^^ e) (run (cut r e) 180) := by
  cases e with
  | false =>
    rw [cut,if_neg (by decide),Bool.xor_false,← run_add]
    refine ⟨?_,h.go.2⟩
    intro t l
    rw [← run_add]
    exact h.go.1 _ (by omega)
  | true =>
    have v := edit_output h rfl
    dsimp only at v
    rw [tail,show lane (toggle a::w) 0=toggle a by rfl,toggle_next] at v
    rw [cut,if_pos rfl,Bool.xor_true]
    exact v

theorem Ready.empty (h : Ready [] b r) (t : Nat) : ¬watch.fires (run r t) := by
  rw [outputs h]
  rintro ⟨i,p,_⟩
  have e : lane [] i=blank := by simp [lane]
  rw [e,blank_report] at p
  contradiction

theorem Ready.finish (h : Ready [check] b r) (t : Nat) :
    watch.fires (run r t) ↔ t=77 ∧ b=false := by
  by_cases e : t<240
  · rw [h.op.2.2.2 _ e]
    cases b <;> simp [Op.report,check]
  apply iff_of_false _ (by omega)
  rw [show t=240+(t-240) by omega,run_add]
  exact h.op.2.2.1.empty _

end Rule30.Two.Quick
