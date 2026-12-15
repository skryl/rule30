import Rule30.TwoSixValveScoutMarker
import Rule30.Stream

/-!
A linear-size finite source. The fixed stationary cell immediately
west of the arithmetic head emits the self-delimiting key one bit
per tick. Only its finite prefix is prescribed.
-/
namespace Rule30.Two.Six.Valve.Loader
open Ray.Field (Board Calibrated)
open Transit.Post (marker)

def right (j : Int) := marker (j-3)
def west (w : List Bool) : Int := -2-↑w.length

def row (w : List Bool) : Row := fun j =>
  if j<west w then false else Stream.prescribe w right (j+3)

def seed (w : List Bool) : Board := ⟨row w,16+w.length⟩

theorem upper (w : List Bool) (j : Int) (l : -2≤j) : (seed w).row j=marker j := by
  change row w j=_
  rw [row,if_neg (by unfold west;omega),Stream.prescribe_right _ _ _ (by omega),
    right,Int.add_sub_cancel]

private theorem shifted (x : Row) (t : Nat) (j : Int) :
    run (fun i => x (i+3)) t j=run x t (j+3) := by
  induction t generalizing j with
  | zero => rfl
  | succ t ih =>
    rw [run,run,Rule30.step,Rule30.step,ih,ih,ih,
      show j-1+3=j+3-1 by omega,show j+1+3=j+3+1 by omega]

theorem emitted (w : List Bool) (t : Nat) (l : t<w.length) :
    run (seed w).row t (-3)=w[t] := by
  have g : run (seed w).row t (-3)=run (fun j => Stream.prescribe w right (j+3)) t (-3) := by
    apply light_cone
    intro j b _
    change row w j=_
    rw [row,if_neg (by unfold west;omega)]
  rw [g,shifted,show (-3:Int)+3=0 by decide,Stream.prescribe_trace,List.getElem?_eq_getElem l]
  rfl

theorem calibrated (w : List Bool) : Calibrated (seed w) := by
  let x := fun i : Nat => row w (west w+↑i)
  have h : x (16+w.length)=true := by
    unfold x
    rw [show west w+↑(16+w.length)=14 by unfold west;omega]
    exact upper w 14 (by decide)
  obtain ⟨i,t,g⟩ := Scout.least ⟨_,h⟩
  refine ⟨⟨0,?_⟩,west w+(i : Int),?_,t,?_⟩
  · rw [Ray.bank,Ruler.origin]
    exact fun j l => upper _ _ (by omega)
  · simp only [seed,west];omega
  intro j l
  by_cases b : j<west w
  · change row w j=_
    rw [row,if_pos b]
  have e := g (j-west w).toNat (by omega)
  unfold x at e
  rw [show west w+↑(j-west w).toNat=j by omega] at e
  exact e

theorem headed (w : List Bool) : Head (seed w) := by
  obtain ⟨t,h⟩ := Scout.headed
  refine ⟨t,?_⟩
  rw [←h]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [encoded (calibrated w),encoded Scout.calibrated,upper _ _ (by omega)]
  rfl

private def blank : Period := ⟨[false],by decide⟩

def encoder : Encoding where
  left := blank
  right := blank
  start := west
  data w := List.ofFn fun j : Fin (17+w.length) => row w (west w+↑j.val)

theorem size (w : List Bool) : (encoder.data w).length=17+w.length := List.length_ofFn

theorem physical (w : List Bool) : encoder.row w=(seed w).row := by
  funext i
  have b (n : Nat) : blank.read n=false := by simp [blank,Period.read]
  change (if i<west w then blank.read _ else if h : (i-west w).toNat<(encoder.data w).length then
    (encoder.data w).get ⟨(i-west w).toNat,h⟩ else blank.read _)=_
  split
  · rename_i l
    change _=row w i
    rw [b,row,if_pos l]
  rename_i l
  split
  · simp only [encoder,List.get_eq_getElem,List.getElem_ofFn,
      show west w+↑(i-west w).toNat=i by omega]
    rfl
  rename_i e
  rw [size] at e
  rw [b,(calibrated w).empty _ (by unfold west at e l;omega)]

end Rule30.Two.Six.Valve.Loader
