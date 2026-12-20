import Rule30.GridRevisitVisitThreeStock

/-!
All three input cells and all three output cells are independently writable. One edited word sets the value of every later operation, with no duplicate storage in the visible prefix.
-/
namespace Rule30.Grid.Revisit.Visit
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open TwentyThree.ArrayBit.Parallel.Ripple (history)
open Arithmetic (Unitriangular Transform)
set_option maxHeartbeats 13000000
set_option maxRecDepth 8000
set_option Elab.async false

namespace Three
open Ruler (frame)

variable {x : Row} {m k v : Nat}

def doneWord (k : Nat) := 0x5426559d+(code k <<< 33)
def slot (z : Int) := z = -33 ∨ z = -35 ∨ z = -37

structure Done (x : Row) (m k : Nat) : Prop where
  east : ∀z : Int,0<z → x z=frame (launch 0) (start m+5) z
  field : ∀r : Nat,r<38 → x (-↑r)=(doneWord k).testBit r

def write (x : Row) (v : Nat) : Row := fun z =>
  if z = -33 then v.testBit 0 else
  if z = -35 then v.testBit 1 else
  if z = -37 then v.testBit 2 else x z

def Shows (x : Row) (v : Nat) :=
  x (-33)=v.testBit 0 ∧ x (-34)=false ∧ x (-35)=v.testBit 1 ∧ x (-36)=false ∧ x (-37)=v.testBit 2

theorem elsewhere (x : Row) (v : Nat) (z : Int) (h : ¬slot z) :
    write x v z=x z := by
  unfold slot at h
  rw [write,if_neg (by omega),if_neg (by omega),if_neg (by omega)]

def fmt (b : Bool) := if b then doneWord else word

theorem asWritten (b : Bool) (k : Nat) :
    Shows (fun z => (fmt b k).testBit (-z).toNat) k := by
  have g : ∀v : Fin 8, (fmt b v).testBit 33=v.val.testBit 0 ∧
      (fmt b v).testBit 34=false ∧ (fmt b v).testBit 35=v.val.testBit 1 ∧
      (fmt b v).testBit 36=false ∧ (fmt b v).testBit 37=v.val.testBit 2 := by
    cases b <;> decide +kernel
  have h : fmt b (k%8)=fmt b k := by cases b <;> simp [fmt,word,doneWord,modCode]
  have t := g ⟨k%8,by omega⟩
  dsimp only at t
  rw [h,show 8=2^3 from rfl] at t
  simp only [Nat.testBit_mod_two_pow,decide_eq_true (by decide : 0<3),
    decide_eq_true (by decide : 1<3),decide_eq_true (by decide : 2<3),Bool.true_and] at t
  exact t

private theorem copy (b : Bool) (e : ∀r : Nat,r<38 → x (-↑r)=(fmt b k).testBit r) :
    Shows x k := by
  obtain ⟨p,q,r,s,t⟩ := asWritten b k
  exact ⟨(e 33 (by decide)).trans p,(e 34 (by decide)).trans q,(e 35 (by decide)).trans r,
    (e 36 (by decide)).trans s,(e 37 (by decide)).trans t⟩

theorem Ready.showing (h : Ready x m k) : Shows x k := copy false h.field
theorem Done.showing (h : Done x m k) : Shows x k := copy true h.field

private theorem assign (b : Bool) (e : ∀r : Nat,r<38 → x (-↑r)=(fmt b k).testBit r)
    (v : Nat) (r : Nat) (l : r<38) : write x v (-↑r)=(fmt b v).testBit r := by
  obtain ⟨f,g,p,s,t⟩ := asWritten b v
  by_cases a : r=33
  · subst r;exact f.symm
  by_cases c : r=35
  · subst r;exact p.symm
  by_cases d : r=37
  · subst r;exact t.symm
  have u : ∀j : Fin 8,∀i : Fin 38,i.val≠33 → i.val≠35 → i.val≠37 →
      (fmt b j).testBit i.val=(fmt b 0).testBit i.val := by cases b <;> decide +kernel
  have q (w : Nat) : (fmt b w).testBit r=(fmt b 0).testBit r := by
    have z := u ⟨w%8,by omega⟩ ⟨r,l⟩ a c d
    cases b <;> simpa [fmt,word,doneWord,modCode] using z
  rw [elsewhere _ _ _ (by unfold slot;omega),e _ l,q k,q v]

theorem Ready.assignWord (h : Ready x m k) (v : Nat) : Ready (write x v) m v := by
  refine ⟨?_,assign (k:=k) false h.field v⟩
  intro z l
  rw [elsewhere _ _ _ (by unfold slot;omega),h.east z l]

theorem Done.assignWord (h : Done x m k) (v : Nat) : Done (write x v) m v := by
  refine ⟨?_,assign (k:=k) true h.field v⟩
  intro z l
  rw [elsewhere _ _ _ (by unfold slot;omega),h.east z l]

end Three

end Rule30.Grid.Revisit.Visit
