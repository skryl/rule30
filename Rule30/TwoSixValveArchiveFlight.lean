import Rule30.TwoSixValveArchiveKeep

/-!
A register transfer between arbitrary earlier and later
checkpoints. For a Y transfer, the X predicate must agree, since
it lies east of the selected bit. X transfers have no such condition.
-/
namespace Rule30.Two.Six.Valve.Archive
open Ray.Field (Board Calibrated)
open Track (Machine Line Listen)
open Dual (offset Encodes)
open Log (Entry)
variable {m : Nat}

def shift (b : Bool) := if b then 0 else 2

def site (v : Machine m) (b : Bool) := offset v+shift b

def arrival (s : Board) (v : Machine m) (k : Nat) := s.after (v.port.now+k)

def Compatible (s : Board) (u v : Machine m) (b : Bool) :=
  ∀ j, j<shift b → (s.after u.port.now).read (offset u+j)=(s.after v.port.now).read (offset v+j)

def Trip (s : Board) (u v : Machine m) (b : Bool) (z : Line) (k : Nat) :=
  Listen s v.port z ∧ Flight s z v.port.now (site v b) (site u b) k

structure Received (s : Board) (u v : Machine m) (b : Bool) (k : Nat) : Prop where
  live : (arrival s v k).read (site v b)=(s.after u.port.now).read (site u b)
  earlier : ∀ j, j<site v b → (arrival s v k).read j=(s.after v.port.now).read j
  timing : k=2^(site v b)*factor s v.port.now (site v b) (site u b)

variable {s : Board} {u v : Machine m} {a c : Entry m} {b : Bool} {k : Nat} {z : Line}

theorem range (g : Encodes s u a) (b : Bool) : site u b<u.port.width := by
  have := g.extent
  unfold site shift;split <;> omega

theorem start (h : Calibrated s) (g : Encodes s u a) (t : Encodes s v c)
    (r : Earlier s u v) (b : Bool) : ∃ z k, Trip s u v b z k := by
  obtain ⟨z,f⟩ := t.listen
  have x := range g b
  have y := range t b
  have w := r.room
  have l : site u b<site v b := by unfold site at *;omega
  exact ⟨z,_,f,first h f.1 (by omega) l v.port.now⟩

theorem Trip.arrive (h : Calibrated s) (g : Encodes s u a) (t : Encodes s v c)
    (r : Earlier s u v) (e : Trip s u v b z k) : Received s u v b k := by
  have x := range g b
  have y := range t b
  have w := r.room
  have l : site u b<site v b := by unfold site at *;omega
  obtain ⟨p,f⟩ := e.2.transfer h e.1.1 (by omega) l
  exact ⟨p.trans (r.same _ x),f,e.2.exact h e.1.1 (by omega) l⟩

theorem Received.saved (e : Received s u v b k) (r : Earlier s u v) (g : Encodes s u a) :
    Saved (arrival s v k) (Ray.ROM.length m) u.first (a.2.map Dual.symbol) := by
  have l := r.room
  exact Archive.saved g (fun j t => (e.earlier j (by unfold site;omega)).trans (r.same j t))

theorem first_digit (g : Encodes s u a) :
    Source s u.port (offset u) (Dual.symbol (data a.2 0)) := by
  have x := g.extent
  obtain ⟨w,t,e⟩ := g.record
  have b := g.valid.1
  have l := t.tape.word w.length (by simp;exact b)
  rw [List.getElem_append_right (Nat.le_refl _)] at l
  simp only [Nat.sub_self,List.getElem_map] at l
  rw [offset,e,data,List.getElem?_eq_getElem b,Option.getD_some]
  apply source l
  rw [offset,e] at x
  omega

theorem Received.pinned (e : Received s u v b k) (g : Encodes s u a)
    (y : Compatible s u v b) :
    Square.Pinned (arrival s v k) (offset v) (Square.span b) (Dual.symbol (data a.2 0)) := by
  have p := (first_digit g).2
  intro j l
  change j<shift b+1 at l
  have b0 : shift b≤2 := by unfold shift;split <;> decide
  rcases Nat.eq_or_lt_of_le (show j≤shift b by omega) with rfl|q
  · exact e.live.trans (p _ (by omega))
  rw [e.earlier _ (by unfold site;omega),←y j q,p _ (by omega)]

theorem Received.prior (e : Received s u v b k) (g : Encodes s v c) :
    ∃ w, Square.Prefix (arrival s v k) (Ray.ROM.length m) w ∧ v.first=w.length := by
  obtain ⟨w,r,y⟩ := g.record
  refine ⟨w,⟨(Log.legal_both.mp r.tape.symbols).1,?_⟩,y⟩
  intro j l
  have x := r.tape.word j (by simp;omega)
  rw [List.getElem_append_left l] at x
  have p : Log.address (Ray.ROM.length m) j+2<site v b := by
    rw [site,offset,y];unfold Log.address;omega
  rw [←x,Log.cell,Log.cell,e.earlier _ (by omega),e.earlier _ (by omega),e.earlier _ p]

end Rule30.Two.Six.Valve.Archive
