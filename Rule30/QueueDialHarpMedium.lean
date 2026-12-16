import Rule30.QueueDialHarpClock

/-! A single periodic western exterior supports every visit, on the unedited orbit and through any finite sequence of late diagnostic toggles. -/
namespace Rule30.Penta.Dial.Harp
open Rule30.Two.Feedback
open Five (Live Held packet act eval)
open Print (stepBy)
open Routing Routing.Op
open Control hiding Word Live
set_option maxRecDepth 5200
set_option maxHeartbeats 260000
set_option Elab.async false
variable {x y : Row} {a b c : Bool} {u v w : List Bool}
open Packet Stride Plan.Packed
open Quint (pick)

def base := Seesaw.medium mount
def start (a b : Bool) := Quint.put base (register a b)
def board (a b : Bool) := Recurrent.turn (start a b)
def Runs (x : Row) (a b : Bool) := ∃z,Ready z base a b ∧ x=Recurrent.turn z

theorem repeats : Rotor.Front.Pulse.eventuallyRepeats base :=
  Seesaw.period (k:=11) (s:=register false false) (t:=register false false)
    (by decide) stable (fun h => exchanged (a:=false) (b:=false) h)

private theorem blank (t : Nat) : run (fun _ => false) t=fun _ => false := by
  induction t with
  | zero => rfl
  | succ t ih => rw [run,ih];rfl

theorem exterior : ∃d : Int,∃p : Nat,0<p ∧ ∀a b,
    (∀i<d,board a b (i-p)=board false false i) ∧
    (∀i<d,board a b i=board false false i) ∧
    ∀i,26<i → board a b i=false := by
  obtain ⟨d,p,hp,g⟩ := repeats
  have m (a b : Bool) (i : Int) (h : i<0) : start a b i=base i :=
    (Quint.placed _ _).base _ h
  refine ⟨min d 0-7,p,hp,fun a b => ⟨?_,?_,?_⟩⟩
  · intro i l
    change run (start a b) 13 (i-p-6)=run (start false false) 13 (i-6)
    rw [show i-p-6=i-6-p by omega,←Recurrent.translate]
    apply light_cone
    intro k _ e
    rw [m _ _ _ (by omega),m _ _ _ (by omega),g _ (by omega)]
  · intro i l
    apply light_cone
    intro k _ e
    rw [m _ _ _ (by omega),m _ _ _ (by omega)]
  · intro i l
    change run (start a b) 13 (i-6)=false
    refine Eq.trans ?_ (congrFun (blank 13) (i-6))
    apply light_cone
    intro k e _
    exact Quint.right _ _ _ (by omega)

theorem live (h : Held x base (register a b)) : Ready x base a b :=
  ⟨h.base.trans (Seesaw.cyclic stable),h.data⟩

theorem running (a b : Bool) : Runs (board a b) a b :=
  ⟨start a b,live (Quint.placed _ _),rfl⟩

theorem transfer (h : Runs x a b) (d : Bool) : Runs (next x d) b (a ^^ d) := by
  obtain ⟨z,f,rfl⟩ := h
  exact ⟨resumeStage z d,live (resumed f d),(movement z d).symm⟩

theorem status (h : Runs x a b) :
    x (-1)=a ∧ x 2=(!(a ^^ b)) ∧ run x 8 (-1)=(a && !b) ∧
    run x 7 0=(!(a && !b)) ∧ run x 86 (-37)=a ∧ run x 85 (-36)=(!a) := by
  obtain ⟨z,f,rfl⟩ := h
  obtain ⟨l,m,n,p⟩ := intake f
  exact ⟨l,m,n,p,delivery f⟩

end Rule30.Penta.Dial.Harp
