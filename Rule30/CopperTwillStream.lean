import Rule30.CopperTwillFrame

/-! Every output lane has an input-independent spacetime address. Editing the carry once between passes toggles every subsequent control bit. -/
namespace Rule30.Copper.Twill
open ForwardLoom.Switch
open Rule30.Copper.Weft (board padded tick place date count scriptSize)
open ForwardLoom.Toggle (atSite)
open Rotor.Front.Pair.Compass.Queue.Flare (site bit same)
open Rule30.Copper.Weft (Script)
open Rule30.Copper.Skein (pin)
open Center.Reverse (word)
set_option Elab.async false

def running (z : Script) (k : Nat) (edit : Bool) :=
  if edit then marked z k else run (board z .first)

theorem pair (u w v : Script) (f : Lens) (p : 0<u.length) (b q e : Bool)
    (h : u.foldl applyTo .first=pin b) (g : w.foldl applyTo (pin (b ^^ e))=pin q) :
    let z := u++w++display f::v
    cell (running z u.length e) z.length (u++w).length=f q := by
  cases e
  · exact showCell (u++w) v f q (by rw [List.foldl_append,h];simpa using g)
  exact showEdited u w v f p b q h (by simpa using g)

variable {α : Type} (p : Plan α)

def row (w : List α) := board (agenda p w) .first
def path (w : List α) (edit : Bool) := running (agenda p w) (w.length+1) edit
def out (w : List α) (edit : Bool) (i j : Nat) :=
  cell (path p w edit) (width p w.length) (boundary p w.length i+1+2*j)
def sub (u : List α) (x : α) (j : Nat) :=
  scan p u++[delta (p.put x)]++labels j (p.bit x)
def next (q : Bool) (u : List α) (x : α) := q ^^ acc p.put u ^^ p.put x

theorem split (u : List α) (x : α) (v : List α) {j : Nat} (h : j<p.n) :
    ∃z,scan p (u++x::v)=sub p u x j++display (p.bit x j)::z := by
  obtain ⟨t,g⟩ := embedded _ (p.bit x) h
  refine ⟨t++scan p v,?_⟩
  rw [scan,List.flatMap_append,List.flatMap_cons,←scan,←scan,sub,lines,g]
  simp only [List.append_assoc,List.cons_append,List.nil_append]

theorem subSize (u : List α) (x : α) (j : Nat) :
    (sub p u x j).length=span p u.length+1+2*j := by
  rw [sub,List.length_append,List.length_append,length,labelsSize];rfl

theorem update (u : List α) (x : α) (j : Nat) (q : Bool) :
    (sub p u x j).foldl applyTo (pin q)=pin (next p q u x) := by
  rw [sub,List.foldl_append,kept,List.foldl_append,applyScan,List.foldl_cons,
    List.foldl_nil,applyTo,moves];rfl

theorem emitted (u : List α) (x : α) (v : List α) {j : Nat} (h : j<p.n) (edit : Bool) :
    let w := u++x::v
    out p w edit u.length j=p.bit x j (next p (acc p.gather w ^^ edit) u x) := by
  let w := u++x::v
  obtain ⟨t,d⟩ := split p u x v h
  have z := pair (leadIn p w) (sub p u x j) t (p.bit x j) (by rw [size];omega)
    _ _ edit (preload p w) (update p u x j _)
  have a : leadIn p w++sub p u x j++display (p.bit x j)::t=agenda p w := by
    rw [List.append_assoc,←d];rfl
  dsimp only at z
  rw [a,size,total,List.length_append (as:=leadIn p w),size,subSize,
    show w.length+1+(span p u.length+1+2*j)=boundary p w.length u.length+1+2*j by
      unfold boundary;omega] at z
  exact z

theorem register (u v : List α) :
    let w := u++v
    let k := boundary p w.length u.length
    run (row p w) (tick k) (place (width p w.length) k+4)=
      (acc p.gather w ^^ acc p.put u) := by
  let w := u++v
  have d : leadIn p w++scan p u++scan p v=agenda p w := by
    rw [List.append_assoc,scan,scan,←List.flatMap_append];rfl
  have h := (Skein.indicators (leadIn p w++scan p u) (scan p v)).1
  rw [d,total,List.length_append,size,length,List.foldl_append,preload,applyScan] at h
  change run (board (agenda p w) .first) (tick (boundary p w.length u.length))
    (place (width p w.length) (boundary p w.length u.length)+4)=_
  rw [boundary,h]
  cases acc p.gather w <;> cases acc p.put u <;> decide

end Rule30.Copper.Twill
