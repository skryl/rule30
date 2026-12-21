import Rule30.BobbinLogicReturnCyclerTwinStreamSpace
import Rule30.BobbinLogicDialSize

/-! Count the spare initial banks. Each recursive call emits the
previous program and arranges two independent selectors around each
bank. This particular compiler pays exponentially for extra rounds. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Stream.Parallel
open HiddenTile.Ivy.Fifo (Word)
open Reel.Dial (sites command)
set_option Elab.async false
set_option maxRecDepth 12000

def slots : Template → Nat
  | .text _ => 0
  | .copy => 1
  | .append a b => slots a + slots b

def copies (c : Call) := slots (program (code c))

theorem area (t : Template) (v w : Word) :
    (5*v.length)*slots t ≤ (raw v w t).length := by
  induction t with
  | text u => rw [slots,Nat.mul_zero];exact Nat.zero_le _
  | copy =>
    rw [slots,Nat.mul_one,raw,Energy.size,bank,List.length_map]
    exact Nat.le_refl _
  | append a b ia ib =>
    rw [slots,Nat.mul_add,raw,List.length_append]
    exact Nat.add_le_add ia ib

theorem sitesExact (t : Reel.Dial.Form) :
    slots (template (translate t))=sites t := by
  induction t with
  | literal => rfl
  | pulse => rfl
  | join a b ia ib => rw [translate,template,slots,ia,ib,sites]

theorem costExact (c : Reel.Dial.Menu) :
    slots (template (signal c))=50*Reel.Dial.width (command c) := by
  rw [signal,sitesExact,(Reel.Dial.table_size c).1]

theorem rowNonempty (q : Digit) (r : Tape) (h : q≠3) :
    1≤(Fifo.steer 3 q r).length := by
  apply Nat.pos_of_ne_zero
  intro a
  have j := Fifo.chosen 3 q r
  rw [List.length_eq_zero_iff.mp a] at j
  exact h (congrArg State.write j.symm)

theorem selectorFloor (c : Reel.Dial.Menu) (h : ∀i,(c i).write≠3) :
    250≤slots (template (signal c)) := by
  rw [costExact,Reel.Dial.width]
  have g (i) : 1≤(command c i).length := rowNonempty _ _ (h i)
  have i := g 0
  have j := g 1
  have k := g 2
  have l := g 3
  have m := g 4
  omega

def needed (f : Choice) (t : Template) := slots (template (setup (issue f t)))

theorem textFloor (f : Choice) (u : Tape) : 250≤needed f (.text u) := by
  rw [needed,issue,setup,select,template,slots,bridgeTo,template,slots,Nat.add_zero]
  exact selectorFloor _ (fun _ => show (4:Digit)≠3 by decide)

theorem neededAdd (f : Choice) (a b : Template) :
    needed f (.append a b)=needed f a + needed f b := rfl

theorem wrappedFloor (f : Choice) (p : Tape) : 501≤needed f (wrapBank p) := by
  rw [wrapBank,neededAdd,neededAdd,show needed f .copy=1 from rfl]
  have i := textFloor f (Drift.convert (Drift.flat 63) p [])
  have j := textFloor f (Drift.convert p (Drift.flat 63) [])
  omega

theorem expanded (f : Choice) (c : Cell) :
    501*slots (template c)≤needed f (template c) := by
  induction c with
  | fixed u => rw [template,slots,Nat.mul_zero];exact Nat.zero_le _
  | count d => exact wrappedFloor f _
  | live => exact wrappedFloor f _
  | join a b ia ib =>
    rw [template,slots,Nat.mul_add,neededAdd]
    exact Nat.add_le_add ia ib

theorem overhead (f : Choice) (c : Call) :
    501*copies c+500≤copies (proceed f c) := by
  let m : Reel.Dial.Menu := fun i => ⟨0,delayed [] 0 (f i)⟩
  let u := Drift.convert (0::Drift.flat 62) (Drift.flat 63) []
  have a := textFloor f u
  have b := selectorFloor m (fun _ => show (0:Digit)≠3 by decide)
  have d := expanded f (code c)
  change 501*(0+slots (template (code c)))+500≤
    0+(needed f (.text u)+needed f (template (code c))+slots (template (signal m)))
  omega

theorem excess (fs : List Choice) (c : Call) :
    501^fs.length*(copies c+1)≤copies (prepare c fs)+1 := by
  induction fs with
  | nil => rw [List.length_nil,Nat.pow_zero,Nat.one_mul];exact Nat.le_refl _
  | cons f fs ih =>
    rw [List.length_cons,Nat.pow_succ,Nat.mul_comm _ 501,Nat.mul_assoc,prepare]
    have j := overhead f (prepare c fs)
    omega

theorem lowerBound (fs : List Choice) (c : Call) (v w : Word) :
    (5*v.length)*(501^fs.length*(copies c+1)-1)≤(input (prepare c fs) v w).length := by
  have l : 501^fs.length*(copies c+1)-1≤copies (prepare c fs) := by
    have j := excess fs c
    omega
  rw [input,rawInput,build,List.length_append]
  exact Nat.le_trans (Nat.mul_le_mul_left _ l)
    (Nat.le_trans (area _ v w) (Nat.le_add_right _ _))

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Stream.Parallel
