import Rule30.PacketPatch
import Rule30.PacketStock

/-!
A loaded target lives on one right-moving ray. It is updated by a
Toffoli step after 84 scans. Five scans later that same raw result
determines the next register for an arbitrary continuation.
-/
namespace Rule30.Diagonal.Packets
open Sections
open GrowingWord (append put one two three)
open Forward (act options)

def nandCode (b : Bool) := options true (!b)
def result (x b d : Bool) := d ^^ (x && b)
def raised (x b d : Bool) : Digit := outPair (!(x && b)) d

theorem raised_bit (x b d : Bool) : (raised x b d).2 = result x b d := by
  cases x <;> cases b <;> cases d <;> rfl

def preload (d : Bool) (t : Tape) :=
  reverseKeys (schedule true 84) (append (relay (!d,d)) (feed t))

def item (x b d : Bool) (t : Tape) := append (block x (nandCode b)) (preload d t)

structure Stage (u : Tape) (n : Nat) (x b d : Bool) (t : Tape) : Prop where
  active : Active u n
  tail : drop u n = item x b d t

variable {u t : Tape} {n : Nat} {x b d : Bool}

theorem Stage.window (h : Stage u n x b d t) : Window u n x (nandCode b) := by
  refine ⟨h.active,?_⟩
  intro i hi
  have e := congrFun h.tail i
  rw [Sections.drop,item,GrowingWord.inside _ _ _ (by rw [block_size];exact hi)] at e
  have a := pick_block x (nandCode b) hi
  rw [pick,List.getElem?_eq_getElem (by rw [block_size];exact hi),Option.getD_some] at a
  exact e.trans a

theorem Stage.load (h : Stage u n x b d t) :
    drop u (n+228) = preload d t := by
  funext i
  have e := congrFun h.tail (228+i)
  rw [drop,item,← block_size x (nandCode b),GrowingWord.beyond,block_size,← Nat.add_assoc] at e
  exact e

theorem Stage.write (h : Stage u n x b d t) :
    Linked (powers u 84) (n+228) (raised x b d) (feed t) := by
  refine ⟨h.window.advance.1,?_⟩
  have a : act (nandCode b) x = !(x && b) := by cases b <;> cases x <;> decide
  rw [h.window.transport,a,h.load,preload,transport,(invert _ _).2,deliver]
  rfl

theorem Linked.here {p : Digit} (h : Linked u n p t) : u n = p := (supply_iff.mp h.tail).1

theorem Stage.sites (h : Stage u n x b d t) :
    u n = (true,x) ∧ (u (n+70)).1 = !b ∧
    (u (n+228)).2 = d ∧ (powers u 84 (n+228)).2 = result x b d := by
  have a := h.window.block 0 (by decide)
  have e := h.window.block 70 (by decide)
  rw [if_neg (by decide)] at e
  have f : act (nandCode b) true = !b := by cases b <;> decide
  have out := congrArg Prod.snd h.write.here
  rw [raised_bit] at out
  refine ⟨a,by rw [e,(commands _).2.2,f],?_,out⟩
  have q := h.window.toffoli
  rw [out,result] at q
  exact (show ∀ a b c : Bool, (a ^^ c) = (b ^^ c) → b=a by decide) _ _ _ q

theorem Stage.exit (h : Stage u n x b d t) :
    Active (powers u 89) (n+241) ∧
    drop (powers u 89) (n+241) = updateTail (result x b d) t := by
  have a := h.write.transfer
  rw [raised_bit,route_action] at a
  rw [show 89=84+5 by decide,Sweep.powers_add,show n+241=n+228+13 by omega]
  exact a

theorem headed (w : Stream) (x : Bool) : updateTail x (stream w) = marked x w := by
  have e : stream w 0 = three := (commands (w 0)).1
  funext i
  cases x with
  | false => exact lower_three e i
  | true =>
    cases i with
    | zero => exact e
    | succ i => exact (if_neg (by omega)).symm

theorem Stage.forward {w : Stream} (h : Stage u n x b d (stream w)) :
    Frame (powers u 89) (n+241) (result x b d) w :=
  ⟨h.exit.1,h.exit.2.trans (headed _ _)⟩

end Rule30.Diagonal.Packets
