import Rule30.CouplerStripeSwitchPriority

/-! Predicted raw temporal words through the second selected
guard for either outcome of the priority test. -/
namespace Rule30.WriteChain.Switch
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray Agree)
variable {x : Row} {k : Int} {p d a b s t : Nat}

theorem Profile.raw (f : Profile p d a b) (h : Station x k s a)
    (j : Int) (l : 0≤j) (v : j<↑d) (w : s+7*(d-1)≤t) :
    ray x t (k+j)=bit (column p (j.toNat+1)) t := by
  have r := (f.each h j.toNat (by omega)).2 t (by omega)
  rwa [show (↑j.toNat:Int)=j by omega] at r

def view (q : Bool) (j : Int) : Nat :=
  if j<0 then template j else
  if q then
    if j<49 then column strip8 (j.toNat+1) else column strip124 ((j-49).toNat+1)
  else
    if j<16 then column strip119 (j.toNat+1) else column strip67 ((j-16).toNat+1)

def limit (q : Bool) : Int := if q then 57 else 237

theorem positive {q r : Bool} (h : (pair q r).Ready x) (o : q=true ∨ r=true)
    (u : 1900≤t) (j : Int) (l : 0≤j) (e : j<limit q) :
    ray x t j=bit (view q j) t := by
  have f := armed h
  have w := held h
  have g := (pairAnswer q r o).1
  rw [message,g,Input.gate] at w
  rw [launch] at f
  rw [view,if_neg (by omega)]
  cases q with
  | false =>
    rw [show (pair false r).near=true by rfl] at f w
    change Station x 0 3 119 at f
    change Station x 16 350 67 at w
    change j<237 at e
    rw [if_neg (by decide)]
    split
    · exact (by simpa using valid119.raw f j l (by omega) (t:=t) (by omega))
    have a := valid67.raw w (j-16) (by omega) (by omega) (t:=t) (by omega)
    rwa [show (16:Int)+(j-16)=j by omega] at a
  | true =>
    rw [show (pair true r).near=false by rfl] at f w
    change Station x 0 3 8 at f
    change Station x 49 350 124 at w
    change j<57 at e
    rw [if_pos rfl]
    split
    · exact (by simpa using valid8.raw f j l (by omega) (t:=t) (by omega))
    have a := valid124.raw w (j-49) (by omega) (by omega) (t:=t) (by omega)
    rwa [show (49:Int)+(j-49)=j by omega] at a

theorem negative {q r : Bool} (h : (pair q r).Ready x)
    (t : Nat) (j : Int) (l : j<0) : ray x t j=bit (template j) t := by
  have g : Agree (-1) x background := by
    intro i e
    by_cases z : i= -1
    · rw [z,h _ (by omega)]
      simp [Input.initial,pair,show background (-1)=false by decide]
    exact (pair q r).steady h i (by omega)
  rw [g.after _ j (by omega),evolves]

theorem known {q r : Bool} (h : (pair q r).Ready x) (o : q=true ∨ r=true)
    (u : 1900≤t) (j : Int) (e : j<limit q) :
    ray x t j=bit (view q j) t := by
  by_cases v : j<0
  · rw [view,if_pos v,negative h t j v]
  exact positive h o u j (by omega) e

end Rule30.WriteChain.Switch
