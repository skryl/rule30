import Rule30.PentaTollBatch

/-! The literal at each specified coordinate can be observed and
toggled independently. At +39 ticks one physical cell equals
XNOR of the literal and the register, for every selected table. -/
namespace Rule30.Penta.Toll.Binary
open Rule30.HiddenTile
open Rule30.HiddenTile.Holly.Home (period)
set_option Elab.async false
variable {u : Feed} {d : Bool} {i j t : Nat} {a : Op} {v w : List Op}

def date (i j : Nat) := period*i+169*j
def center (j : Nat) : Int := -78*↑j
def site (j : Nat) := center j-1
def visit (x : Row) (i j : Nat) := drift x (date i j) (center j)

theorem here (x : Row) (i j : Nat) :
    visit x i j=Recurrent.frame (run x (period*i)) (13*j) := by
  rw [visit,frame,drift,date,run_add,drift,center]
  rw [show 169*j=13*(13*j) by omega,show (-78:Int)*↑j= -6*↑(13*j:Nat) by omega]

theorem arrive (g : block u i=v++a::w) (d : Bool) :
    At (a::w) (visit (board u d) i v.length) (last u i) (v.foldl value (reg u d i)) := by
  have h := slot u d i
  rw [g] at h
  rw [here]
  exact At.suffix v h

theorem contact (g : block u i=v++a::w) (d : Bool) :
    let x := board u d
    let t := date i v.length
    let z := center v.length
    let r := v.foldl value (reg u d i)
    run x t (site v.length)=a.1 ∧ run x t (z+3)=r ∧ run x t (z+5)=(!r) ∧
    run x (t+39) (z-15)=(!a.1) ∧ run x (t+39) (z-14)=a.1 ∧
    run x (t+39) (z-11)=(a.1==r) ∧
    run x (t+169) (z-75)=value r a ∧ run x (t+169) (z-73)=(!value r a) := by
  have h := arrive g d
  obtain ⟨q,_,b,m,s,l,e⟩ := h.query
  obtain ⟨f,p⟩ := h.test
  simp only [visit,drift,Fir.view_run,←run_add,Fir.view] at q b m s l e f p
  exact ⟨q,b,m,s,l,e,f,p⟩

def edge (x : Row) (i j : Nat) : Film := fun t =>
  if t<date i j then run x t else
    run (Recurrent.toggle (run x (date i j)) (site j)) (t-date i j)

theorem edge.resumes (x : Row) (q : date i j≤t) (k : Nat) :
    edge x i j (t+k)=run (edge x i j t) k := by
  rw [edge,edge,if_neg (by omega),if_neg (by omega),←run_add,
    show t+k-date i j=t-date i j+k by omega]

theorem edge.edited (x : Row) (i j : Nat) :
    Fir.view (edge x i j (date i j)) (center j)=Recurrent.toggle (visit x i j) (-1) := by
  funext r
  rw [edge,if_neg (by omega),Nat.sub_self,Fir.view,run,Recurrent.toggle,
    Recurrent.toggle,visit,coordinate,site]
  by_cases g : r= -1
  · rw [if_pos (by omega),if_pos g]
  rw [if_neg (by omega),if_neg g]

theorem alternative (g : block u i=v++a::w) (d : Bool) :
    let m := edge (board u d) i v.length
    At (flip a::w) (Fir.view (m (date i v.length)) (center v.length)) (last u i)
      (v.foldl value (reg u d i)) := by
  dsimp only
  rw [edge.edited]
  exact (arrive g d).query.2.1

end Rule30.Penta.Toll.Binary
