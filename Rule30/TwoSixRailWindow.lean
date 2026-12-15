import Rule30.TwoSixRailKey
import Rule30.DoublePortLocal

/-!
A right-edge window may end anywhere. Fill the unobserved part
with a single guard cell and blanks so the usual finite-board
ray reader is defined. The guard is outside the trusted lane and
outside every raw query used in the completeness argument.
-/
namespace Rule30.Two.Six.Rail
open Ray.Field (Board Calibrated)
open Rotor.Front.Pair.Compass.Bell.Port (Lane)
open Ruler (frame)

def Window (x : Row) (v : List Bool) :=
  ∃ r : Int, Log.RightEdge x r ∧ ∀ j (h : j<v.length), v[j]=x (r-↑j)

def grab (s : Board) (n : Nat) :=
  List.ofFn fun j : Fin n => s.row (14-↑j.val)

def clip (v : List Bool) : Board :=
  ⟨fun j => if j=14-↑v.length then true else (Log.unpack v).row j,v.length⟩

def capacity (v : List Bool) := (v.length-10)/3
def text (v : List Bool) := read (clip v).row (capacity v)

variable {w v : List Bool} {t : Nat}

theorem right (w : List Bool) (t : Nat) :
    Log.RightEdge (run (encoder.row w) t) (14+↑t) := by
  rw [physical]
  have h := (calibrated w).after t
  refine ⟨h.high,?_⟩
  intro j l
  have z := h.empty (j-↑t) (by omega)
  change run (install w).row t (j-↑t+↑t)=false at z
  rwa [Int.sub_add_cancel] at z

theorem window (w : List Bool) (t n : Nat) :
    Window (run (encoder.row w) t) (grab ((install w).after t) n) := by
  refine ⟨_,right w t,?_⟩
  intro i b
  simp only [grab,List.getElem_ofFn,physical]
  change run (install w).row t (14-↑i+↑t)=_
  rw [show (14:Int)-↑i+↑t=14+↑t-↑i by omega]

theorem Window.agree (h : Window (run (encoder.row w) t) v) (j : Int)
    (l : 14-↑v.length<j) : (clip v).row j=((install w).after t).row j := by
  obtain ⟨r,a,b⟩ := h
  rw [Log.unique_right a (right w t),physical] at b
  by_cases u : 14<j
  · simp only [clip,Log.unpack,if_neg (by omega : ¬j=14-↑v.length),if_pos u,
      ((calibrated w).after t).empty j u]
  have g : (14-j).toNat<v.length := by omega
  simp only [clip,Log.unpack,if_neg (by omega : ¬j=14-↑v.length),if_neg u,
    List.getElem?_eq_getElem g,Option.getD_some,b _ g]
  change run (install w).row t (14+↑t-↑(14-j).toNat)=run (install w).row t (j+↑t)
  rw [show (14:Int)+↑t-↑(14-j).toNat=j+↑t by omega]

theorem Window.head (h : Window (run (encoder.row w) t) v) (g : 10≤v.length)
    (i : Int) (l : 5≤i) : (clip v).row i=Ray.bank t i := by
  rw [h.agree i (by omega)]
  exact Ruler.same (Rail.head w) t _ l

theorem Window.calibrated (h : Window (run (encoder.row w) t) v) (g : 10≤v.length) :
    Calibrated (clip v) := by
  refine ⟨⟨t,h.head g⟩,14-↑v.length,Int.le_refl _,?_,?_⟩
  · simp only [clip,if_true]
  intro i b
  simp only [clip,Log.unpack,if_neg (by omega : ¬i=14-↑v.length),
    if_neg (by omega : ¬i>14),List.getElem?_eq_none (by omega : v.length≤(14-i).toNat),
    Option.getD_none]

theorem Window.local_read (h : Window (run (encoder.row w) t) v) (g : 10≤v.length) :
    text v=read ((install w).after t).row (capacity v) := by
  have a := align_eq (h.head g)
  have b : ∀ i≥5, ((install w).after t).row i=Ray.bank t i := Ruler.same (Rail.head w) t
  rw [text,read,read,a,align_eq b]
  exact Double.Depth.lane_same_at (a:=15-↑v.length) (Ruler.same
    (fun i l => h.agree i (by omega)) _) 5 64 _ (by unfold capacity;omega)

theorem read_prefix (x : Row) {j n : Nat} (l : j≤n) : read x j<+:read x n := by
  suffices ∀ c : Lane, c.read j<+:c.read n from this _
  induction j generalizing n with
  | zero => exact fun _ => ⟨_,rfl⟩
  | succ j ih =>
    cases n with
    | zero => omega
    | succ n =>
      intro c
      obtain ⟨tail,f⟩ := ih (show j≤n by omega) c.next
      exact ⟨tail,by rw [Lane.read,Lane.read,List.cons_append,f]⟩

theorem Window.compatible (h : Window (run (encoder.row w) t) v) (g : 10≤v.length) :
    ∃ z, w<+:z ∧ text v<+:z := by
  let n := max (capacity v) w.length
  refine ⟨read ((install w).after t).row n,?_,?_⟩
  · obtain ⟨tail,e⟩ := read_all w t n (Nat.le_max_right ..)
    exact ⟨tail,e.symm⟩
  rw [h.local_read g]
  exact read_prefix _ (Nat.le_max_left ..)

theorem Window.recovered (h : Window (run (encoder.row w) t) v)
    (g : radius w.length<v.length) : w<+:text v := by
  unfold radius at g
  rw [h.local_read (by omega)]
  obtain ⟨tail,e⟩ := read_all w t (capacity v) (by unfold capacity;omega)
  exact ⟨tail,e.symm⟩

end Rule30.Two.Six.Rail
