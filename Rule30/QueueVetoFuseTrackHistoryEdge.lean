import Rule30.QueueVetoFuseTrackHistory

/-! Extract the local four-cell check from an actual row containing
a first deviation at a. No restriction is imposed on farther cells. -/
namespace Rule30.QueueVeto.FuseTrack.History
open Rotor.Front.Pair.Compass.Queue.Flare
set_option maxRecDepth 8192
set_option Elab.async false

theorem validAt (p : Int) (u v w : Bool) : Check p u v w := by
  let k : Fin 143 := ⟨(p%143).toNat,by omega⟩
  have d : (↑k.val:Int)=p%143 := by dsimp [k];omega
  have g := valid k u v w
  have m (r : Int) : (↑k.val+r)%143=(p+r)%143 := by omega
  have z : (↑k.val:Int)%143=p%143 := by omega
  simp only [Check,Test,bit,cost,Int.sub_eq_add_neg,Int.add_assoc,m,z] at g ⊢
  exact g

def Edge (x : Row) (a p : Int) := Base x a p ∧ x a≠bit p
def rate (x : Row) (a p : Int) := cost p (x (a+1)) (x (a+2)) (x (a+3))

variable {x : Row} {a b p : Int}

theorem Edge.test (g : Edge x a p) :
    rate x a p≤17 ∧ Test p (rate x a p) (step x (a-1)) (step x a)
      (step x (a+1)) (step x (a+2)) := by
  have h := validAt p (x (a+1)) (x (a+2)) (x (a+3))
  have u : x (a-2)=bit (p-2) := by rw [g.1 _ (by omega)];congr 1;omega
  have v : x (a-1)=bit (p-1) := by rw [g.1 _ (by omega)];congr 1;omega
  rw [step,step,step,step,
    show a-1-1=a-2 by omega,Int.sub_add_cancel,Int.add_sub_cancel,
    show a+1+1=a+2 by omega,show a+2-1=a+1 by omega,show a+2+1=a+3 by omega,
    u,v,Bool.eq_not_of_ne g.2]
  exact h

theorem Edge.lower (g : Edge x a p)
    (k : Edge (step x) b (p+39+(b-a))) : a-1≤b := by
  apply Int.le_of_not_gt
  intro l
  apply k.2
  exact (g.1.next (d:=true) (by simp)) b (by change b<a-1;omega) |>.trans
    (same (by rw [show back true=1 from rfl];omega))

end Rule30.QueueVeto.FuseTrack.History
