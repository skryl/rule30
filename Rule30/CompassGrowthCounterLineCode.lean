import Rule30.CompassGrowthCounterLineWall

/-!
A linear-size patch between the same fixed period and a blank
upper tail. Changing the initial control bit edits just one site.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line
open Stop (detector)
open Pulse (Word)

def station (ps : List Pins) := 8*ps.length
def firstSite (ps : List Pins) := point (station ps) ps

def seed (ps : List Pins) (b : Bool) : Row := fun i =>
  if i<firstSite ps then tail ps (firstSite ps-i).toNat
  else if i=firstSite ps then b else false

variable (ps : List Pins) (b : Bool)

theorem geometry :
    firstSite ps=13+105*↑ps.length ∧ arrival (station ps) ps=209*ps.length+26 := by
  unfold firstSite station point Queue.Flare.terminal Queue.Flare.gate arrival Stop.alarm
  omega

theorem placed : Ready (seed ps b) (station ps) ps := by
  intro i hi
  rw [seed,firstSite,if_pos (by omega),show
    (point (station ps) ps-(point (station ps) ps-↑i)).toNat=i by omega]

theorem loaded : value (seed ps b) (station ps) ps=b := by
  simp [seed,value,firstSite]

theorem launch : detector.eventually (seed ps b) ↔ eval ps b=false := by
  rw [(placed ps b).event (Nat.le_refl _),loaded]

theorem timing (h : eval ps b=false) :
    detector.fires (run (seed ps b) (209*ps.length+26)) ∧
      ∀ t<209*ps.length+26, ¬detector.fires (run (seed ps b) t) := by
  rw [←(geometry ps).2]
  exact (placed ps b).first (Nat.le_refl _) (by rw [loaded,h])

theorem isolated (c : Bool) :
    seed ps c=Growth.replace (seed ps b) (firstSite ps) c := by
  funext i
  simp only [seed,Growth.replace]
  split <;> split <;> first | rfl | omega

theorem lower : ∀ i<6, seed ps b i=Queue.Flare.bit (12+i) := by
  intro i hi
  have a := (placed ps b).wall (Nat.zero_le _)
  simp only [run] at a
  rw [a _ (by unfold Stop.left Queue.Flare.gate station;omega)]
  exact Queue.Flare.same (by unfold Stop.left Queue.Flare.gate station;omega)

def encode (f : Word → List Pins × Bool) : Encoding where
  left := Stop.exterior
  right := Watched.code.right
  start _ := 6
  data u :=
    let v := f u
    List.ofFn fun i : Fin (8+105*v.1.length) => seed v.1 v.2 (6+↑i.val)

theorem encoded (f : Word → List Pins × Bool) (w : Word) :
    (encode f).row w=seed (f w).1 (f w).2 := by
  funext i
  rw [Encoding.row]
  simp only [encode]
  split
  · rename_i h
    rw [Stop.exterior_read,lower _ _ _ h]
    congr 1
    omega
  dsimp only
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    rw [show (6:Int)+↑(i-6).toNat=i by omega]
  rename_i h
  simp only [List.length_ofFn] at h
  rw [seed,(geometry _).1,if_neg (by omega),if_neg (by omega)]
  simp [Watched.code,Period.read]

theorem Ready.split {qs : List Pins} {n : Nat} {z : Row} (h : Ready z n (ps++qs)) :
    Ready (run z ps.length) n qs ∧
      value (run z ps.length) n qs=eval ps (value z n (ps++qs)) := by
  induction ps generalizing z with
  | nil => exact ⟨h,rfl⟩
  | cons p ps ih =>
    rw [List.cons_append] at h
    rw [List.length_cons,Nat.add_comm,run_add,List.cons_append,eval,←h.written]
    exact ih h.next

theorem live (qs : List Pins) :
    let n := station (ps++qs)
    let z := run (seed (ps++qs) b) ps.length
    Ready z n qs ∧ value z n qs=eval ps b ∧
      ∀ c,detector.eventually (Growth.replace z (point n qs) c) ↔ eval qs c=false := by
  obtain ⟨h,e⟩ := Ready.split ps (placed (ps++qs) b)
  rw [loaded] at e
  exact ⟨h,e,fun c => (h.intervene (by unfold station;rw [List.length_append];omega) c).2.2⟩

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line
