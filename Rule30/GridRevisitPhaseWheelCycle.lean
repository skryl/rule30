import Rule30.GridRevisitPhaseWheelRoute
import Rule30.GridRevisitPhaseWheelCheck

/-!
Three 1194-cell sections add one to a four-state register. The
chaining recurrence holds from every incoming state. At each
return the western continuation is exactly the intended one.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Wheel
open HiddenTile.Restart (Past)

def placePart (a : Part) (j : Int) (w : Row) := load a (plate a) j w
def turn (j : Int) (w : Row) :=
  placePart .first j (placePart .second (j-315) (placePart .third (j-624) w))
def circuit (j : Int) : Nat → Row → Row
  | 0,w => w
  | n+1,w => turn j (circuit (j-935) n w)

variable {z w : Row} {j b : Int} {i : Fin 4} {a : Part}

theorem pass (h : Edge z j a.src i) (u : ∀r,r<j → z r=placePart a j w r) :
    Edge (run z a.cost) (a.port j) a.dst (a.send i) ∧
    ∀r,r<a.port j → run z a.cost r=w r := travel h u (verified a i)

theorem one (h : Edge z j .a i) (u : ∀r,r<j → z r=turn j w r) :
    Edge (run z 2647) (j-935) .a (i+1) ∧
    ∀r,r<j-935 → run z 2647 r=w r := by
  unfold turn at u
  obtain ⟨a,b⟩ := pass (a:=.first) h u
  rw [show Part.first.port j=j-315 by simp only [Part.port,Part.cost];omega] at a b
  obtain ⟨c,d⟩ := pass (a:=.second) a b
  rw [show Part.second.port (j-315)=j-624 by simp only [Part.port,Part.cost];omega,←run_add] at c d
  obtain ⟨e,f⟩ := pass (a:=.third) c d
  have k := (by decide +kernel : ∀i : Fin 4,
    Part.third.send (Part.second.send (Part.first.send i))=i+1) i
  rw [show Part.third.port (j-624)=j-935 by simp only [Part.port,Part.cost];omega,←run_add] at e f
  rw [k] at e
  exact ⟨e,f⟩

def advance (i : Fin 4) (n : Nat) : Fin 4 := ⟨(i.val+n)%4,by omega⟩

theorem many (n : Nat) (h : Edge z j .a i) (u : ∀r,r<j → z r=circuit j n w r) :
    Edge (run z (2647*n)) (j-935*↑n) .a (advance i n) ∧
    ∀r,r<j-935*↑n → run z (2647*n) r=w r := by
  induction n generalizing z j i with
  | zero =>
    have e : advance i 0=i := (by decide : ∀i,advance i 0=i) i
    simp only [Nat.mul_zero,run,Int.natCast_zero,Int.mul_zero,Int.sub_zero,e]
    exact ⟨h,u⟩
  | succ n ih =>
    simp only [circuit] at u
    obtain ⟨v,r⟩ := one h u
    have t := ih v r
    have e : advance i (n+1)=advance (i+1) n := by
      apply Fin.ext
      simp only [advance,Fin.val_add]
      omega
    rw [show 2647*(n+1)=2647+2647*n by omega,run_add,
      show j-935*↑(n+1:Nat)=j-935-935*↑n by omega,e]
    exact t

theorem placePart_finite (h : Past w b) (l : b≤a.port j) :
    Past (placePart a j w) (b-4*↑a.cost) := by
  intro r u
  have g := h.underneath l (Dock.tone (a.src.phase+13)) a.cost
  rw [placePart,load,if_pos (by unfold Part.port at l;omega)]
  exact g r u

theorem turn_finite (h : Past w b) (l : b≤j-935) :
    Past (turn j w) (b-4*2647) := by
  have c := placePart_finite (a:=.third) (j:=j-624) h (by simp only [Part.port,Part.cost];omega)
  have d := placePart_finite (a:=.second) (j:=j-315) c (by simp only [Part.port,Part.cost];omega)
  have e := placePart_finite (a:=.first) (j:=j) d (by simp only [Part.port,Part.cost];omega)
  rw [show b-4*↑Part.third.cost-4*↑Part.second.cost-4*↑Part.first.cost=
    b-4*2647 by simp only [Part.cost];omega] at e
  exact e

theorem finite (n : Nat) (h : Past w b) (l : b≤j-935*↑n) :
    Past (circuit j n w) (b-4*↑(2647*n:Nat)) := by
  induction n generalizing j with
  | zero => simpa [circuit]
  | succ n ih =>
    rw [circuit,show b-4*↑(2647*(n+1):Nat)=b-4*↑(2647*n:Nat)-4*2647 by omega]
    exact turn_finite (ih (j:=j-935) (by omega)) (by omega)

end Rule30.Grid.Revisit.PhaseCounter.Wheel
