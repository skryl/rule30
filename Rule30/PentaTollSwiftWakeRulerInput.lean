import Rule30.PentaTollSwiftWakeRulerChange

/-!
Two genuine inputs can differ in a single A literal. With B high,
their complete first rows differ only in the one generated sum.
Every later difference, including every change of the alarm, is
necessarily mediated by that single cell.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.ArrayGate
set_option Elab.async false
set_option maxHeartbeats 1700000

def Inputs.toggle (p : Inputs) : Inputs := {p with a := !p.a}
def origin (i : Nat) : Int := -(12*(↑i:Int)+9)

variable {w : List Inputs} {i : Nat} {p : Inputs} {x : Row} {j : Int}

theorem existsAt (h : w[i]?=some p) : i<w.length :=
  (List.getElem?_eq_some_iff.mp h).choose

theorem literal (h : w[i]?=some p) :
    seed (data (w.set i p.toggle))=Stream.flip (seed (data w)) (origin i) := by
  funext j
  rw [Stream.flip,seed,seed]
  by_cases e : (-j)/12=(↑i:Int)
  · rw [e,entry,entry,h,List.getElem?_set_self (existsAt h)]
    by_cases a : (-j)%12=9
    · rw [a,if_pos (by unfold origin;omega)]
      simp [bits,Inputs.toggle]
    rw [if_neg (by unfold origin;omega)]
    simp [bits,a,Inputs.toggle]
  rw [if_neg (by unfold origin;omega)]
  have same : data (w.set i p.toggle) ((-j)/12)=data w ((-j)/12) := by
    unfold data
    split
    · rfl
    exact List.getElem?_set_ne (by omega)
  rw [same]

theorem isolated (a : x (j-1)=true) (b : x (j+1)=true) :
    run (Stream.flip x j) 1=Stream.flip (run x 1) (j+1) := by
  funext r
  conv => rhs; unfold Stream.flip
  by_cases l : r=j-1
  · rw [l,if_neg (by omega)]
    simp only [run,step,Int.sub_add_cancel,Stream.flip,if_neg (by omega : j-1-1≠j),
      if_neg (by omega : j-1≠j),a,localRule,Bool.true_or]
  by_cases m : r=j
  · rw [m,if_neg (by omega)]
    simp only [run,step,Stream.flip,if_neg (by omega : j-1≠j),
      if_neg (by omega : j+1≠j),b,localRule,Bool.or_true]
  by_cases u : r=j+1
  · rw [u,if_pos rfl]
    simp only [run,step,Int.add_sub_cancel,Stream.flip,if_pos rfl,
      if_neg (by omega : j+1≠j),if_neg (by omega : j+1+1≠j),localRule]
    exact (show ∀ a b : Bool,(!a ^^ b)= !(a ^^ b) by decide) _ _
  rw [if_neg u]
  exact light_cone (fun k l' u' => (Stream.single x j).2 k (by omega))

theorem sole (h : w[i]?=some p) (on : p.b=true) :
    run (seed (data (w.set i p.toggle))) 1=
      Stream.flip (run (seed (data w)) 1) (origin i+1) := by
  rw [literal h]
  apply isolated
  · rw [origin,show -(12*↑i+9)-1= -(12*(↑i:Int)+10) by omega,
      packet _ _ _ (by decide) (by decide),entry,h]
    rfl
  rw [origin,show -(12*↑i+9)+1= -(12*(↑i:Int)+8) by omega,
    packet _ _ _ (by decide) (by decide),entry,h]
  exact on

theorem sumSite (h : w[i]?=some p) :
    run (seed (data w)) 1 (origin i+1)=p.sum := by
  have e : data w i=some p := by rw [entry,h]
  have s := (generated e).1
  rw [slot,Ruler.frame,Int.natCast_one,show -(address i-2)=origin i by
    unfold address origin;omega] at s
  exact s

theorem causal (h : w[i]?=some p) (on : p.b=true) (u : Nat) :
    run (Stream.flip (run (seed (data w)) 1) (origin i+1)) u=
      run (seed (data (w.set i p.toggle))) (1+u) := by
  rw [run_add,sole h on]

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.ArrayGate
