import Rule30.TwoFeedbackLoop

/-!
A finite patch, with a common periodic left tail and blank right
side, initializes all pairs of natural counters. The canonical
choice uses h=Y and b=0. A separate low bit may also be supplied
without changing any site of the left tape.
-/
namespace Rule30.Two.Feedback
open Recurrent Recurrent.Line

def seed (u : Row) (b : Bool) : Row := fun i =>
  if i<0 then u i else if i<102 then (word (packet b)).testBit i.toNat else false

theorem start (u : Row) (b : Bool) : At (seed u b) u (packet b) := by
  refine ⟨fun _ hi => if_pos hi,?_⟩
  intro i hi
  rw [seed,if_neg (by omega),if_pos (by omega),Int.zero_add,show (i:Int).toNat=i by omega]

def length (x h : Nat) := 40*(x+h+1)

private theorem end_tail (h : Nat) : Tail (finish h) (length 0 h) := by
  induction h with
  | zero => exact control_tail (n:=0) (y:=ground) (fun _ _ => rfl) (true,true)
  | succ h ih =>
    rw [finish,show length 0 (h+1)=length 0 h+40 by unfold length;omega]
    exact control_tail ih _

theorem tape_tail (x h : Nat) : Tail (tape x h) (length x h) := by
  induction x generalizing h with
  | zero => exact end_tail h
  | succ x ih =>
    rw [tape]
    intro i hi
    apply control_tail (ih (h-1))
    unfold length at *
    omega

/-- A uniform list input uses unary runs separated by false. -/
def args : List Bool → Nat × Nat × Bool
  | [] => (0,0,false)
  | true::w => let r := args w; (r.1+1,r.2)
  | false::w => (0,w.tail.length,w.headD false)

def input (x h : Nat) (b : Bool) := List.replicate x true ++ [false,b] ++ List.replicate h true

theorem args_input (x h : Nat) (b : Bool) : args (input x h b)=(x,h,b) := by
  induction x with
  | zero => simp [input,args,List.headD]
  | succ x ih =>
    rw [show input (x+1) h b=true::input x h b by simp [input,List.replicate_succ],args,ih]

def period : Period :=
  ⟨List.ofFn (fun i : Fin 12238 => ring.testBit (12237-i.val)),by rw [List.length_ofFn];decide⟩

def empty : Period := ⟨[false],by decide⟩

def patch (p : Period) (offset : List Bool → Int) (width : List Bool → Nat)
    (f : List Bool → Row) : Encoding :=
  ⟨p,empty,offset,fun w => List.ofFn fun i : Fin (width w) => f w (offset w+i.val)⟩

theorem patched {p : Period} {offset : List Bool → Int} {width : List Bool → Nat}
    {f : List Bool → Row} (w : List Bool)
    (lo : ∀ i < offset w, p.read (offset w-i-1).toNat = f w i)
    (hi : ∀ i ≥ offset w+width w, f w i=false) :
    (patch p offset width f).row w=f w := by
  funext i
  simp only [Encoding.row,patch,List.length_ofFn]
  split
  · exact lo i ‹_›
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    congr 1
    omega
  · rw [hi i (by omega)]
    simp [Period.read,empty]

def span (w : List Bool) := 272+12238*length (args w).1 (args w).2.1

def row (w : List Bool) := seed (tape (args w).1 (args w).2.1) (args w).2.2

def encoding := patch period (fun w => -↑(span w)) (fun w => span w+102) row

theorem encoding_row (w : List Bool) : encoding.row w=row w := by
  apply patched
  · intro i hi
    have h := tape_tail (args w).1 (args w).2.1
    simp only [span] at hi ⊢
    rw [row,seed,if_pos (by omega),h i (by omega),ground,if_pos (by omega)]
    simp only [Period.read,period,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
    congr 1
    omega
  · intro i hi
    rw [row,seed,if_neg (by omega),if_neg (by omega)]

theorem launch (x h : Nat) (b : Bool) : Ready (encoding.row (input x h b)) x h b := by
  rw [encoding_row,row,args_input]
  exact start _ _

theorem initialized (x y : Nat) : View (source x y) (encoding.row (input x y false)) :=
  .launch (launch x y false)

end Rule30.Two.Feedback
