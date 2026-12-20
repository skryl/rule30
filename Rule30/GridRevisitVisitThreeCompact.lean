import Rule30.GridRevisitVisitThreeWind

/-!
Only 38 finite cells are needed. The western tail is blank and the entire eastern half-line is the repetition of binary 0x694d3. During each return, all three raw cells at a marked input or its five-tick output can be written independently.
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

def compact (k : Nat) : Row := fun z =>
  if 0<z then wind 0 z else (word k).testBit (-z).toNat

def lag (b : Bool) : Nat := if b then 5 else 0

structure Aligned (x : Row) (b : Bool) (k : Nat) : Prop where
  east : East x (lag b)
  cells : Block38 (western x) (fmt b k)

variable {x : Row} {b : Bool} {k t a n : Nat}

theorem prepared (k : Nat) : Aligned (compact k) false k := by
  refine ⟨fun _ l => if_pos l,?_⟩
  intro r l
  change compact k _=_
  rw [compact,if_neg (by omega),Int.neg_neg]
  simp [fmt]

theorem exterior (k : Nat) (z : Int) :
    (z< -37 → compact k z=false) ∧
    (0<z → compact k z=(0x694d3:Nat).testBit (19-(z-1).toNat%20)) := by
  constructor
  · intro l
    have q := blank k z l
    rw [deck,if_neg (by omega)] at q
    rw [compact,if_neg (by omega)]
    exact q
  intro l
  have f : ∀r : Fin 20,phaseBit 0 r=(0x694d3:Nat).testBit (19-r.val) := by decide +kernel
  rw [compact,if_pos l,wind]
  simpa only [phaseBit,Nat.mod_mod] using f ⟨(z-1).toNat%20,by omega⟩

theorem Aligned.showing (h : Aligned x b k) : Shows x k := by
  obtain ⟨p,q,r,s,t⟩ := asWritten b k
  exact ⟨(h.cells 33 (by decide)).trans p,(h.cells 34 (by decide)).trans q,
    (h.cells 35 (by decide)).trans r,(h.cells 36 (by decide)).trans s,
    (h.cells 37 (by decide)).trans t⟩

theorem Aligned.edit (h : Aligned x b k) (v : Nat) :
    Aligned (write x v) b v := by
  have eq (w : Nat) : fmt b (w%8)=fmt b w := by cases b <;> simp [fmt,word,doneWord,modCode]
  have f : ∀i j : Fin 8, ∀r : Fin 38, write (fun z => (fmt b i).testBit (-z).toNat)
      j (-↑r.val)=(fmt b j).testBit r.val := by
    cases b <;> decide +kernel
  constructor
  · intro z l
    rw [elsewhere _ _ _ (by unfold slot;omega),h.east z l]
  intro r l
  have w := f ⟨k%8,by omega⟩ ⟨v%8,by omega⟩ ⟨r,l⟩
  dsimp only at w
  have p : x (-↑r)=(fmt b k).testBit r := h.cells _ l
  simp only [western,write,p]
  rw [eq k,eq v] at w
  simp only [write,Int.neg_neg,Int.toNat_ofNat,Nat.testBit_mod_two_pow] at w
  rw [show 8=2^3 from rfl,Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow] at w
  exact w

theorem shadow (h : East x t) (p : (8+t)%12=n%12)
    (d : ∀r<38,western x r=Dispatch.strip a n r) (j : Nat) :
    ∀r<38,western (frame x j) r=Dispatch.strip a (n+j) r := by
  induction j with
  | zero => rwa [Ruler.origin,Nat.add_zero]
  | succ j ih =>
    have w : Dispatch.wire (8+(t+j))=Dispatch.wire (n+j) := by
      unfold Dispatch.wire;congr 1;omega
    rw [western_next,(h.stays j).input,w,←Nat.add_assoc,clockNext]
    exact fillLocal ih _

theorem Aligned.track (h : Aligned x false k) (j : Nat) :
    ∀r<38,western (frame x j) r=Dispatch.strip (8192*k) (start 0+j) r := by
  apply shadow h.east (by decide)
  intro r l
  exact (h.cells _ l).trans ((atStart k 0) _ l).symm

theorem Aligned.finish (h : Aligned x false k) : Aligned (frame x 5) true (k+1) := by
  refine ⟨h.east.stays 5,?_⟩
  intro r l
  exact (h.track 5 _ l).trans (atFive k 0 _ l)

theorem Aligned.next (h : Aligned x true k) : Aligned (frame x 98299) false k := by
  constructor
  · intro z l
    rw [h.east.stays 98299 _ l]
    unfold wind phaseBit
    rw [show (lag true+98299)%12=lag false%12 from rfl]
  have d (r : Nat) (l : r<38) :
      western x r=Dispatch.strip (8192*(k+7)) (start 0+5) r := by
    have g := atFive (k+7) 0 r l
    rw [nextWord,show code (k+7+0+1)=code k by unfold code;omega] at g
    exact (h.cells _ l).trans g.symm
  intro r l
  have e := shadow h.east (by decide) d 98299 r l
  rw [show start 0+5+98299=start 1 from rfl] at e
  have z := atStart (k+7) 1 r l
  rw [word,show code (k+7+1)=code k by unfold code;omega] at z
  exact e.trans z

end Three

end Rule30.Grid.Revisit.Visit
