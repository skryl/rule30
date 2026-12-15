import Rule30.TwoSixValveDualFlow

/-!
At every dispatch the instruction chooses a single tap, with
no comparison of the three digits or observation delay. The
proof relates both physical predicates to the represented state.
-/
namespace Rule30.Two.Six.Valve.Dual
open Ray (Table Label)
open Ray.Field (Board)
open Track (Machine Ready Listen Line)
open Log (Entry address)

variable {m : Nat}

def coded (a : Entry m) : Entry m := (a.1,a.2.map symbol)

def offset (u : Machine m) := address (Ray.ROM.length m) u.first

def raw (s : Board) (u : Machine m) (z : Line) (axis : Bool) :=
  Track.raw s z u.port.now (offset u+if axis then 0 else 2)

def branch (s : Board) (u : Machine m) (z : Line) (p : Table m) :=
  let op := p u.pc
  let axis := Ray.selects op
  let b := raw s u z axis
  choose u.pc op (if axis then b else !b)

structure Encodes (s : Board) (u : Machine m) (a : Entry m) : Prop where
  valid : Log.valid a
  pc : u.pc=a.1
  digits : u.digits=a.2.length
  record : ∃ w, Ready s (Ray.ROM.length m) (w++a.2.map symbol) u.port ∧ u.first=w.length

variable {s : Board} {u : Machine m} {a : Entry m} {z : Line}

theorem coded_valid (h : Log.valid a) : Log.valid (coded a) := by
  refine ⟨by simpa [coded] using h.1,?_⟩
  intro i
  by_cases t : i<a.2.length
  · have v := h.2 i
    rw [data,List.getElem?_eq_getElem t,Option.getD_some] at v
    simp only [coded,data,List.getElem?_eq_getElem (show i<(a.2.map symbol).length by simpa),
      Option.getD_some,List.getElem_map]
    exact legal v
  simp only [coded,data,List.getElem?_eq_none (show (a.2.map symbol).length≤i by
    rw [List.length_map];omega),Option.getD_none]
  decide

theorem Encodes.listen (h : Encodes s u a) : ∃ z, Listen s u.port z :=
  h.record.choose_spec.1.known

theorem Encodes.stored (h : Encodes s u a) (l : Listen s u.port z) :
    Track.letter s u.port z (Ray.ROM.length m) u.first=symbol (data a.2 0) := by
  obtain ⟨w,g,e⟩ := h.record
  have t := h.valid.1
  have x : u.first<(w++a.2.map symbol).length := by
    simp only [List.length_append,List.length_map,e];omega
  rw [g.value l x,List.getElem_append_right (by omega)]
  simp only [data,e,Nat.sub_self,List.getElem_map,List.getElem?_eq_getElem t,Option.getD_some]

theorem Encodes.cells (h : Encodes s u a) (l : Listen s u.port z) :
    raw s u z true=decide (data a.2 0%2≠0) ∧
    raw s u z false=decide (data a.2 0%3=0) := by
  have f : ∀ a b c, (Log.triple a b c).testBit 0=a ∧ (Log.triple a b c).testBit 2=c := by
    decide
  have t := h.stored l
  have g := h.valid.2 0
  rw [←low g,←high g,←t]
  exact ⟨(f ..).1.symm,(f ..).2.symm⟩

theorem Encodes.command (h : Encodes s u a) (p : Table m) (l : Listen s u.port z) :
    branch s u z p=select a.1 (data a.2 0) (p a.1) := by
  rw [branch,h.pc,←selection]
  obtain ⟨x,y⟩ := h.cells l
  cases t : Ray.selects (p a.1) <;> simp [zero,x,y]

end Rule30.Two.Six.Valve.Dual
