import Rule30.BobbinStationArray

/-!
The first 23 commands generate the two-input NAND. A list of independent
keep/invert commands then writes running parity at the same site.
The control bit itself is visible at site -29 at each launch.
-/
namespace Rule30.Quad.Command.BobbinStation.Bank
open Flight (Blank)
open Stream (wire)
open Compact (Suffix)
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 10000

def initialOps := script.take 23
def opcode (d : Bool) : Op := if d then .invert else .keep
def ops (s : List Bool) := s.map opcode
def allOps (s : List Bool) := initialOps++ops s
def row (s : List Bool) (p q : Bool) : Row := fun i =>
  if i≤0 then program (allOps s) (-i).toNat else (Pair.entry p q).testBit (i-1).toNat

def fold (b : Bool) (s : List Bool) := s.foldl Bool.xor b
def value (s : List Bool) (p q : Bool) := fold (Pair.nand p q) s
def time (s : List Bool) := 6256+s.length*272
def issued (s : List Bool) := time s+8

variable (s : List Bool) (p q : Bool)

theorem priorCount : initialOps.length*272=6256 := by
  rw [initialOps,List.length_take,count]
  decide

theorem countOps : (ops s).length=s.length := List.length_map _

theorem size : (allOps s).length*272=time s := by
  rw [allOps,List.length_append,Nat.add_mul,priorCount,countOps,time]

theorem cleanOps : Op.erase∉allOps s := by
  have a : Op.erase∉initialOps := by decide +kernel
  simp only [allOps,List.mem_append,ops,List.mem_map]
  rintro (h|⟨d,_,e⟩)
  · exact a h
  cases d <;> contradiction

theorem initial :
    Input (row s p q) (program (allOps s)) true ∧ Suffix (row s p q) 1 (Pair.entry p q) := by
  have e : Same (row s p q) (input 0 p q) := by
    intro i hi
    rw [row,input,load,if_neg (by omega),if_neg (by omega)]
    rfl
  constructor
  · apply make
    · intro i
      rw [row,if_pos (by omega),show (-(0-↑i:Int)).toNat=i by omega]
    · rw [e _ (by decide)]
      exact (ready 0 p q).data
    intro j lo hi
    rw [e _ (by omega),show j=1+↑(j-1).toNat by omega,
      (ready 0 p q).digits (by omega),if_neg (by omega)]
  intro i
  rw [e _ (by omega)]
  exact (entry _ _).2 i

theorem beginning :
    Input (row s p q) (wire initialOps (program (ops s))) true := by
  have h := (initial s p q).1
  rw [program,allOps,Stream.linked] at h
  exact h

theorem matching (t : Nat) (lt : t≤6256) :
    Same (run (row s p q) t) (run (input 0 p q) t) := by
  have z := ready 0 p q
  have e : script=initialOps++script.drop 23 := (List.take_append_drop _ _).symm
  rw [e,Stream.linked] at z
  apply earlier (beginning s p q) z _ _ (by rw [priorCount];exact lt)
  intro i hi
  rw [row,input,load,if_neg (by omega),if_neg (by omega)]
  rfl

theorem start :
    let x := row s p q
    run x 8 1=p ∧ run x 552 1=q ∧ run x 1088 1081=p ∧
    run x 1088 537=q ∧ run x 5992 1=Pair.nand p q := by
  obtain ⟨a,b,c,d,e⟩ := inputs 0 p q
  exact ⟨(matching s p q _ (by decide) _ (by decide)).trans a,
    (matching s p q _ (by decide) _ (by decide)).trans b,
    (matching s p q _ (by decide) _ (by decide)).trans c,
    (matching s p q _ (by decide) _ (by decide)).trans d,
    (matching s p q _ (by decide) _ (by decide)).trans e⟩

theorem blank : Blank (row s p q) 62 := by
  intro i hi
  change run (row s p q) 0 i=false
  rw [matching s p q 0 (by decide) _ (by omega)]
  exact (growing 0 p q 0).2 i (by omega)

theorem linked :
    Input (run (row s p q) 6256) (program (ops s)) (Pair.nand p q) := by
  obtain ⟨b,h⟩ := Stream.passage (beginning s p q)
  rw [priorCount] at h
  have r : Input (Relay.initial p q) Relay.P.wire true := prepared _ _ _
  have a := (computer r 22).2
  change (!(run (Relay.initial p q) 6256 6))=run (Relay.initial p q) 5992 1 at a
  have e (t : Nat) (j : Int) (ht : t≤6256) (hj : 0<j) :
      run (row s p q) t j=run (Relay.initial p q) t j :=
    (matching s p q _ ht _ hj).trans (common 0 p q _ (by omega) _ hj)
  rw [←e _ _ (by decide) (by decide),←e _ _ (by decide) (by decide),h.data,
    Bool.not_not,(start s p q).2.2.2.2] at a
  rw [a] at h
  exact h

private theorem header : ∀ a b : Bool, ∀ i : Fin 34,
    (Home.word a b).testBit (6495+i.val)=(signal .imply true).testBit i.val := by
  decide +kernel

private theorem suffix (a b : Bool) : Home.word a b >>> 6529=Pair.entry a b := by
  cases a <;> cases b <;> decide +kernel

theorem edge (i : Int) (lo : -33≤i) : row s p q i=Home.row p q i := by
  by_cases u : 0<i
  · let k := (i-1).toNat
    have w := (initial s p q).2 k
    rw [←suffix p q,Nat.testBit_shiftRight,(Home.entry p q).2,
      show (1:Int)+↑k=i by unfold k;omega,
      show (-6528:Int)+↑(6529+k:Nat)=i by unfold k;omega] at w
    exact w.symm
  have h := beginning s p q
  have first : initialOps=.imply::initialOps.drop 1 := by decide +kernel
  rw [first,Stream.wire] at h
  let k := (i+33).toNat
  have x := h.signal k (by unfold k;omega)
  have w := header p q ⟨k,by unfold k;omega⟩
  dsimp only at w
  rw [x,(Home.entry p q).2,show (-33:Int)+↑k=i by unfold k;omega,
    show (-6528:Int)+↑(6495+k:Nat)=i by unfold k;omega] at w
  exact w.symm

end Rule30.Quad.Command.BobbinStation.Bank
