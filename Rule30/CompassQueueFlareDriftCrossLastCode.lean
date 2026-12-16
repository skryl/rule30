import Rule30.CompassQueueFlareDriftCrossLastTail

/-! The rule table, two tails and contact sites stay fixed. The position of the three-cell patch uses only the input length. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift.Cross.Last
open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice slide slideRun slideWord)
open Mill.Socket (bare clock Quiet Hit)
open Scan (pairs zeros low high source)
open Duet (Cfg Word)
set_option Elab.async false

variable {x : Row} {p q i n t m j : Nat} {a b c : Bool} {u v w : Word} {d f g : Cfg}

variable {r s k : Nat}
open Scan.Switch (arrive testAt)
open Bell.Crest.Scan.Relay (Contact)
open Center.Reverse (word)

def sizeOfWord (w : Word) := (w.length-12)/4
def operand (w : Word) (i : Nat) := w[i]?.getD false
def args (w : Word) := Mill.Two.endpoints 0 (operand w 1) (operand w (w.length-6))
def program (w : Word) := Mill.Socket.code (last (sizeOfWord w))
def code : Encoding where
  left := Mill.Socket.west
  right := Mill.Socket.east
  start w := (program w).start (args w)
  data w := (program w).data (args w)

theorem shape (w : Word) :
    code.left.bits.length=143 ∧ code.right.bits.length=143 ∧
    code.start w=24+286*↑(last (sizeOfWord w)) ∧ (code.data w).length=3 :=
  Mill.Socket.extent _ (args w)

theorem fetch (n : Nat) (a b : Bool) :
    let w := tape n a b
    sizeOfWord w=n ∧ operand w 1=a ∧ operand w (w.length-6)=b := by
  dsimp only
  refine ⟨by unfold sizeOfWord;rw [length];omega,rfl,?_⟩
  rw [operand,length,tape,List.getElem?_append_right
    (by simp only [List.length_append,Scan.pairs_length,show (left a).length=6 by rfl];omega),
    show 12+4*n-6-(left a++pairs (2*n)).length=0 by
      simp only [List.length_append,Scan.pairs_length,show (left a).length=6 by rfl];omega]
  rfl

theorem installed (n : Nat) (a b : Bool) :
    code.row (tape n a b)=board (last n) a b := by
  have f : ∀w,code.row w=(program w).row (args w) := by
    intro w;funext i
    simp only [Encoding.row,code,program,Mill.Socket.code]
  have z := fetch n a b
  rw [f,program,args,z.1,z.2.1,z.2.2,Mill.Socket.identified];rfl

theorem separate (n : Nat) (a b : Bool) :
    let x := code.row (tape n a b)
    let l := Mill.Socket.lhs (last n) true
    let r := Mill.Socket.rhs (last n)
    x l=(!a) ∧ x r=(!b) ∧ code.row (tape n (!a) b)=Copy.flip x l ∧
      code.row (tape n a (!b))=Copy.flip x r := by
  dsimp only
  rw [installed,installed,installed]
  exact literals _ _ _

theorem truth (n : Nat) (a b : Bool) :
    let w := tape n a b
    let x := code.row w
    let k := last n
    let t := testAt k
    (∀j<k,run x (testAt j) 10=true) ∧
    run x t 10=highBit a b ∧ Scan.source w k=single (run x t 10) ∧
    (∀j<k,¬CTS.halted (Scan.source w j)) ∧
    (run x t 10=false → First (event w) (k+1) ∧ First (double (trace x 2)) (t+15)) ∧
    (run x t 10=true → (∀j,¬event w j) ∧ Quiet (trace x 2)) := by
  dsimp only
  rw [installed,read (by unfold last;omega : 0<last n)]
  have f := generated n a b
  have z := f.trans (lastStep (highBit a b))
  have v := response (last n) a b
  refine ⟨fun _ g => previous g a b,rfl,f.1,f.2,?_,?_⟩
  · intro h
    have u : a≠b := by intro g;subst b;cases a <;> contradiction
    rw [h] at z
    rw [show testAt (last n)+15=stamp (last n) by unfold testAt stamp;omega]
    exact ⟨z.first rfl,(v.2.1 u).first⟩
  intro h
  have u : a=b := by cases a <;> cases b <;> first | rfl | contradiction
  rw [h] at z
  exact ⟨z.always (fun j => ((Scan.forever 0).2 j).1),v.2.2 u⟩

def allowed (w : Word) := ∃n a b,w=tape n a b

theorem intrinsic (h : allowed w) :
    (∃t,double (trace (code.row w) 2) t) ↔
    Halts CTS.next CTS.halted (CTS.initial Duet.table w) := by
  obtain ⟨n,a,b,rfl⟩ := h
  have z := (truth n a b).2.2.2.2
  cases e : run (code.row (tape n a b)) (testAt (last n)) 10
  · exact iff_of_true ⟨_,(z.1 e).2.1⟩ ⟨_,(z.1 e).1.1⟩
  exact iff_of_false (fun ⟨j,p⟩ => (z.2 e).2.absent _ p)
    (fun ⟨j,p⟩ => (z.2 e).1 j p)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift.Cross.Last
