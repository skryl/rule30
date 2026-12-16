import Rule30.QueueDialSeesawField

/-! A finite initial patch on common periodic exteriors. Start the clock at the genuine early pin, thirteen ticks into the comparison block. -/
namespace Rule30.Penta.Dial.Seesaw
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


def base (c : Bool) := medium (load c)
def start (c a b : Bool) := Quint.put (base c) (Quint.encode a b)
def board (c a b : Bool) := Recurrent.turn (start c a b)
def state (c a b : Bool) (j : Nat) := Quint.pick a (result c a b) j
def slot (c : Bool) (j : Nat) := cost c*j

theorem phaseAt (c a b : Bool) (j : Nat) :
    Held (stepBy (start c a b) (slot c j)) (load c (base c))
      (Quint.encode (state c a b j) b) := by
  have t : Held (stepBy (start c a b) (slot c j)) (base c)
      (Quint.encode (state c a b j) b) := by
    induction j with
    | zero =>
      rw [slot,Nat.mul_zero,Print.initial]
      exact Quint.placed _ _
    | succ j ih =>
      have p : Held (stepBy (start c a b) (slot c j)) (load c (base c))
          (Quint.encode (state c a b j) b) :=
        ⟨ih.base.trans (cyclic (stable c)),ih.data⟩
      have q : state c a b (j+1)=result c (state c a b j) b := by
        have m : result c (result c a b) b=a :=
          (by decide : ∀x y z:Bool,result x (result x y z) z=y) c a b
        unfold state Quint.pick
        split <;> split <;> first | rfl | exact m.symm | omega
      rw [q,show slot c (j+1)=slot c j+cost c from Nat.mul_succ _ _,Print.split]
      exact complete p
  exact ⟨t.base.trans (cyclic (stable c)),t.data⟩

theorem repeats (c : Bool) : Rotor.Front.Pulse.eventuallyRepeats (base c) :=
  period (k:=cost c) (s:=Quint.encode false false) (t:=Quint.encode (result c false false) false)
    (by rw [length];split <;> decide) (stable c) (fun h => complete h)

private theorem zero (t : Nat) : run (fun _ => false) t=fun _ => false := by
  induction t with
  | zero => rfl
  | succ t ih => rw [run,ih];rfl

theorem fixed (c : Bool) : ∃d : Int,∃p : Nat,0<p ∧ ∀a b,
    (∀i<d,board c a b (i-p)=board c false false i) ∧
    (∀i<d,board c a b i=board c false false i) ∧
    ∀i,26<i → board c a b i=false := by
  obtain ⟨d,p,hp,g⟩ := repeats c
  have m (a b : Bool) (i : Int) (h : i<0) : start c a b i=base c i :=
    (Quint.placed _ _).base _ h
  refine ⟨min d 0-7,p,hp,fun a b => ⟨?_,?_,?_⟩⟩
  · intro i l
    change run (start c a b) 13 (i-p-6)=run (start c false false) 13 (i-6)
    rw [show i-p-6=i-6-p by omega,←Recurrent.translate]
    apply light_cone
    intro k _ e
    rw [m _ _ _ (by omega),m _ _ _ (by omega),g _ (by omega)]
  · intro i l
    apply light_cone
    intro k _ e
    rw [m _ _ _ (by omega),m _ _ _ (by omega)]
  · intro i l
    change run (start c a b) 13 (i-6)=false
    refine Eq.trans ?_ (congrFun (zero 13) (i-6))
    apply light_cone
    intro k e _
    exact Quint.right _ _ _ (by omega)

end Rule30.Penta.Dial.Seesaw
