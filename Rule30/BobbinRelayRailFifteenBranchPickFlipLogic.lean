import Rule30.BobbinRelayRailFifteenBranchPickFlipBridge

/-!
The stored marker bit can be written by testing another counter
or by evaluating a five-state program. The independent suffix is
preserved. There is a single physical zero contact for both paths.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Flip
open RingScan Carry Shadow.Control
set_option Elab.async false
set_option maxHeartbeats 4000000

def lookup (s : Tape) := Dispatch.input (bridge s)

variable {x s : Tape} {n i : Nat} {a : State} {w : Rail.Word}

theorem zero (h : Loaded x n i (lookup s)) :
    At (passes x 3) (n+98) (incoming (i == 0) 0) ∧ drop (passes x 3) (n+98)=s :=
  crossZero (Dispatch.ordinary h)

theorem signal (h : Loaded x n i (lookup s)) :
    passes x 3 (n+13)=(i == 0) :=
  Dispatch.contact (s:=bridge s) h

theorem forced (h : Loaded x n i (lookup s)) (v : Bool) :
    At (replace (passes x 3) (n+13) v) (n+98) (incoming v 0) ∧
    drop (replace (passes x 3) (n+13) v) (n+98)=s :=
  crossZero (Dispatch.forced h v)

def stockWord : Rail.Word → Tape → Tape
  | [],s => Contact.instruction (logic s)
  | b::w,s => packed b (stockWord w s)

def table (w : Rail.Word) (s : Tape) := Dispatch.input (stockWord w s)
def distance (w : Rail.Word) := 131+36*w.length
def depth (w : Rail.Word) := 6+3*w.length

theorem fold (h : Contact.Ready x n a (Contact.instruction (logic s))) :
    At (passes x 3) (n+115) (incoming (Dispatch.active a) 0) ∧
    drop (passes x 3) (n+115)=s := by
  have e (a : State) : Contact.target a (Contact.value a)=folded (Dispatch.active a) := by
    decide +revert +kernel
  have r := Contact.next h
  rw [e] at r
  exact crossLogic r

theorem combine (h : Contact.Ready x n a (stockWord w s)) :
    At (passes x (3+3*w.length)) (n+(115+36*w.length))
      (incoming (Dispatch.active (Rail.eval w a)) 0) ∧
    drop (passes x (3+3*w.length)) (n+(115+36*w.length))=s := by
  induction w generalizing n x a with
  | nil => exact fold h
  | cons b w ih =>
    rw [List.length_cons,show 3+3*(w.length+1)=3+(3+3*w.length) by omega,
      passes_add,show n+(115+36*(w.length+1))=n+36+(115+36*w.length) by omega]
    exact ih (Dispatch.step (b:=b) h)

theorem program (h : Loaded x n i (table w s)) :
    At (passes x (depth w)) (n+distance w) (incoming (Dispatch.result w (i == 0)) 0) ∧
    drop (passes x (depth w)) (n+distance w)=s := by
  rw [show depth w=3+(3+3*w.length) by unfold depth;omega,passes_add,
    show n+distance w=n+16+(115+36*w.length) by unfold distance;omega]
  exact combine (w:=w) (Dispatch.ordinary h)

theorem pin (h : Loaded x n i (table w s)) :
    passes x 3 (n+13)=(i == 0) :=
  Dispatch.contact (s:=stockWord w s) h

theorem redirect (h : Loaded x n i (table w s)) (v : Bool) :
    At (passes (replace (passes x 3) (n+13) v) (3+3*w.length)) (n+distance w)
      (incoming (Dispatch.result w v) 0) ∧
    drop (passes (replace (passes x 3) (n+13) v) (3+3*w.length)) (n+distance w)=s := by
  rw [show n+distance w=n+16+(115+36*w.length) by unfold distance;omega]
  exact combine (w:=w) (Dispatch.forced h v)

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Flip
