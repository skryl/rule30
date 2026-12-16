import Rule30.QueueDialQuintMedium

/-! The word 010000 exchanges two arbitrary bits. Editing the sampled cell exchanges the same pair with just its first component complemented. -/
namespace Rule30.Penta.Dial.Quint
open Rule30.Two.Feedback
open Five (Live Held packet act eval)
open Print (stepBy)
open Routing Routing.Op
open Control hiding Word Live
set_option maxRecDepth 5200
set_option maxHeartbeats 260000
set_option Elab.async false
variable {x y : Row} {a b c : Bool} {u v w : List Bool}

def rest := [true,false,false,false,false]
def script := false::rest
def medium := west script
def board (a b : Bool) := put medium (encode a b)
def Ready (x : Row) (a b : Bool) := Held x medium (encode a b)
def hop (x : Row) := stepBy x 6
def edited (x : Row) := stepBy (alternative x) 5
def atStage (x : Row) (j : Nat) := stepBy x (6*j)
def pick (a b : Bool) (j : Nat) := if j%2=0 then a else b

theorem installed (a b : Bool) : Ready (board a b) a b := placed _ _

theorem exteriors : ∃d : Int,∃p : Nat,0<p ∧ ∀a b,
    (∀i<d,board a b (i-p)=board a b i) ∧ ∀i,7<i → board a b i=false := by
  obtain ⟨d,p,h,g⟩ := periodic script (by decide)
  refine ⟨min d 0,p,h,fun a b => ⟨?_,right _ _⟩⟩
  intro i l
  have r := installed a b
  exact (r.base _ (by omega)).trans ((g _ (by omega)).trans (r.base _ (by omega)).symm)

theorem exchange (a b : Bool) :
    Five.eval rest (Five.act false (encode a b))=encode b a := by decide +revert +kernel

theorem swap (h : Ready x a b) :
    run x 11 (-1)=a ∧ Ready (hop x) b a ∧ Ready (edited x) b (!a) := by
  have f : Live x (false::rest) medium (encode a b) := loaded (u:=script) (by decide) h
  obtain ⟨k,t⟩ := key f
  have r := f.next.finish
  have s := t.finish
  rw [exchange] at r s
  refine ⟨k,?_,s⟩
  rw [hop,show 6=1+5 from rfl,Print.split]
  exact r

theorem advance (x : Row) (j : Nat) : atStage x (j+1)=hop (atStage x j) := by
  rw [atStage,Nat.mul_succ,Print.split]
  rfl

theorem phases (h : Ready x a b) (j : Nat) : Ready (atStage x j) (pick a b j) (pick b a j) := by
  induction j with
  | zero => rw [atStage,Nat.mul_zero,Print.initial];exact h
  | succ j ih =>
    have e (a b : Bool) : pick a b (j+1)=pick b a j := by
      unfold pick
      split <;> split <;> first | rfl | omega
    rw [advance,e a b,e b a]
    exact (swap ih).2.1

theorem route (h : Ready x a b) (j : Nat) :
    run (atStage x j) 11 (-1)=pick a b j ∧
    Ready (edited (atStage x j)) (pick b a j) (!pick a b j) := by
  have p := swap (phases h j)
  exact ⟨p.1,p.2.2⟩

end Rule30.Penta.Dial.Quint
