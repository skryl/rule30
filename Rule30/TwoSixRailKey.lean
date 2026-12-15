import Rule30.TwoSixRail

/-!
The program and one terminated base-six record form a prefix code.
No extra header for the total bit length is necessary. An arbitrary
continuation after that key gives exactly the same decoded source.
-/
namespace Rule30.Two.Six.Rail
open Arithmetic (Tape Agree)
open Ray (Table)
open Log (Entry valid raw)

def key {m : Nat} (p : Table m) (a : Entry m) := Log.bits (Log.table p) (raw a)
def tape (w : List Bool) : Tape := fun i => w[i]?.getD false
def arity (w : List Bool) := Ray.Fast.scan (tape w) 0 w.length
def program (w : List Bool) (m : Nat) := Ray.ROM.decode (tape w) m
def cell (w : List Bool) (m : Nat) := Pilot.cell (tape w) (Ray.ROM.length m)
def count (w : List Bool) (m : Nat) :=
  Ray.Fast.scan (fun j => decide (cell w m j=7)) 0 w.length
def source (w : List Bool) (m : Nat) :=
  Log.record m (List.ofFn (fun j : Fin (count w m) => cell w m j.val))

variable {m k : Nat} {p : Table m} {a : Entry m} {v : List Bool}

theorem span (p : Table m) (a : Entry m) :
    (key p a).length=Ray.ROM.length m+3*((raw a).length+1) := by
  rw [key,Log.size,Log.header_length]

theorem enough (h : key p a<+:v) : (key p a).length≤v.length := h.length_le

theorem agrees (h : key p a<+:v) (j : Nat) (l : j<(key p a).length) :
    tape v j=(Log.setup (Log.table p) (raw a)).read j := by
  obtain ⟨tail,rfl⟩ := h
  rw [tape,List.getElem?_eq_getElem (by rw [List.length_append];omega),Option.getD_some,
    List.getElem_append_left l,Log.sample (Log.nonempty a) _ l]
  rfl

theorem header (h : key p a<+:v) (g : valid a) :
    Agree (Ray.ROM.length m) (tape v) (Ray.ROM.bits p) := by
  intro j l
  rw [agrees h j (by rw [span];omega),(Log.origin p a g).rom _ l]

theorem number (h : key p a<+:v) (g : valid a) : arity v=m := by
  have l := enough h
  rw [span] at l
  unfold Ray.ROM.length at l
  rw [arity,Ray.Fast.scan_eq]
  exact Ray.ROM.header (header h g) (by omega)

theorem recover (h : key p a<+:v) (g : valid a) : program v m=p :=
  Ray.ROM.recover (header h g)

theorem placed (h : key p a<+:v) (g : valid a) (j : Nat) (l : j≤(raw a).length) :
    cell v m j=(raw a)[j]?.getD 7 := by
  have u := Log.written (Log.table p) (Log.nonempty a) g.raw
  rw [Log.header_length] at u
  have t : cell v m j=Log.cell (Log.setup (Log.table p) (raw a)) (Ray.ROM.length m) j := by
    rw [cell,Pilot.cell,Log.cell,agrees h _ (by rw [span];unfold Log.address;omega),
      agrees h _ (by rw [span];unfold Log.address;omega),
      agrees h _ (by rw [span];unfold Log.address;omega)]
  rw [t]
  rcases Nat.eq_or_lt_of_le l with rfl|b
  · rw [u.endAt,List.getElem?_eq_none (by omega),Option.getD_none]
  rw [u.word _ b,List.getElem?_eq_getElem b,Option.getD_some]

theorem size (h : key p a<+:v) (g : valid a) : count v m=(raw a).length := by
  let f := fun j => decide (cell v m j=7)
  let n := Odometer.first f v.length
  obtain ⟨_,before,last⟩ := Odometer.first_spec f v.length
  rw [count,Ray.Fast.scan_eq]
  change n=(raw a).length
  by_cases u : (raw a).length<n
  · have z : f (raw a).length=false := before _ u
    rw [show f (raw a).length=true by
      unfold f
      rw [placed h g _ (by omega),List.getElem?_eq_none (by omega),Option.getD_none]
      decide] at z
    contradiction
  by_cases r : n<(raw a).length
  · have k : (raw a)[n]<7 := g.raw _ (List.getElem_mem r)
    have q : n=v.length := last (by
      change f n=false
      rw [show f n=decide (cell v m n=7) from rfl,placed h g _ (by omega),
        List.getElem?_eq_getElem r,Option.getD_some,decide_eq_false (by omega)])
    have l := enough h
    rw [span] at l;omega
  omega

theorem original (h : key p a<+:v) (g : valid a) : source v m=a := by
  rw [source,size h g]
  have u : (List.ofFn (fun j : Fin (raw a).length => cell v m j.val))=raw a := by
    apply List.ext_getElem List.length_ofFn
    intro j _ l
    rw [List.getElem_ofFn,placed h g _ (by omega),List.getElem?_eq_getElem l,Option.getD_some]
  rw [u]
  exact Log.recovered Log.closed.empty g

theorem unique {q : Table k} {b : Entry k}
    (h : key p a<+:v) (g : valid a) (h' : key q b<+:v) (g' : valid b) :
    m=k ∧ HEq p q ∧ HEq a b := by
  have e := (number h g).symm.trans (number h' g')
  subst k
  exact ⟨rfl,heq_of_eq ((recover h g).symm.trans (recover h' g')),
    heq_of_eq ((original h g).symm.trans (original h' g'))⟩

end Rule30.Two.Six.Rail
