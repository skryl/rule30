import Rule30.BobbinLogicReturnCyclerTwinRecover

/-! A single take word must reproduce both stopped heads. For each
head and each incoming west digit, compute the two normalized words
on the sides of the first register. The remainders after deleting
the touching zeros and the total number of those zeros are fixed. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Front
open Action (act below)
open Reel (ticks)
open Turing (push)
set_option Elab.async false
set_option maxRecDepth 25000

def openBack : Nat → Tape → Tape
  | 0,w => w
  | n+1,w => 0::Normal.move 2 (openBack n w)

theorem opening (c : Control) (n : Nat) :
    back c n=openBack n (back c) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [openBack,←ih,back,Five.store,Action.rep,List.append_assoc,send.append]
    change 0::Branch.sec (Five.store n++(c.mid++c.last)) (2+4)=_
    rw [Normal.add]
    rfl

def trimZeros : Tape → Tape
  | [] => []
  | i::w => if i=0 then trimZeros w else i::w

theorem stripZero (w : Tape) (n : Nat) : trimZeros (ticks 0 n++w)=trimZeros w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change trimZeros (0::(ticks 0 n++w))=_
    rw [trimZeros,if_pos rfl,ih]

theorem sameRight {u x w y : Tape} {n : Nat}
    (j : seed u=seed w) (d : u++x=w++(ticks 0 n++y)) : trimZeros x=trimZeros y := by
  rw [seedForm u,seedForm w,j,List.append_assoc,List.append_assoc] at d
  have z := congrArg trimZeros (List.append_cancel_left d)
  rw [stripZero,stripZero,stripZero] at z
  exact z

variable {c v : Control} {s r : Digit} {b : Bool}

def frontFrom (v : Control) (s : Digit) := fromSeed s (seed (profile v))
def restFrom (v : Control) (s : Digit) :=
  let raw := residual false (Turing.pop false) s v
  (send 4 (plan true raw 0 0)).ones.drop (frontFrom v s).length

theorem afterTake (h : Check false (Turing.pop false) s v c)
    (k : endpoint c=4) (e : frontFrom v s=profile c) :
    restFrom v s=back c := by
  have t : send 0 (plan true (residual false (Turing.pop false) s v) 0 0)=
      send 0 (plan true c 0 0) := h.2 0 0
  have j := evaluate t
  rw [normalize k] at j
  unfold restFrom
  dsimp only
  rw [j,e,List.drop_left]

def Sync (v : Control) (s r : Digit) :=
  let f := frontFrom v s
  let y := openBack r.val (restFrom v s)
  let l := below f (beginAt true r)
  let u := below y (endAt true r)
  act f (beginAt true r)=endAt true r ∧
  seed l=seed (profile v) ∧ trimZeros u=trimZeros (back v) ∧
  span false 4 l u=measure false v+(25*r.val+(Turing.digit (Turing.sense s)).val)

instance (v : Control) (s r : Digit) : Decidable (Sync v s r) := by
  unfold Sync
  infer_instance

theorem pairedCuts (a : Check true (push true (Turing.sense s) r) r c v)
    (l : Legal r) (k : endpoint v=4) (e : frontFrom v s=profile c)
    (g : restFrom v s=back c) : Sync v s r := by
  let o := push true (Turing.sense s) r
  have pos : 0<o.scale := by change 0<625;decide
  have z := pushCut a pos k
  have b := checked a pos
  have p := (quiet b).1.trans k
  have j := cutBoth a l (by intro e;contradiction)
  dsimp only at j
  rw [p,Bool.not_true,adjustment k] at j
  rw [p,k,Bool.not_true] at b
  have h := b.same
  unfold Sync
  rw [e,g,←opening]
  refine ⟨z.1,?_,?_,rangePush a l pos k⟩
  · rw [show below (profile c) (beginAt true r)=profile (residual true o r c)
        from (sendAgain a.1).2,seed,h];rfl
  · exact sameRight (n:=o.add) (congrArg (fun w : State => w.ones.reverse) h) j

open Turing
variable {σ : Type} {p : Table σ} {u : Phase (Option σ) → Control}

def screen (v : Control) :=
  measure false v≤8 ∧ frontFrom v 0=frontFrom v 1 ∧ restFrom v 0=restFrom v 1 ∧
    ∀ s r : Fin 3, Sync v ⟨s.val,by omega⟩ ⟨r.val,by omega⟩

instance (v : Control) : Decidable (screen v) := by unfold screen;infer_instance

theorem synchronized (h : passes p u) : screen (u (.take none)) := by
  let v := u (.take none)
  have front (s : Fin 3) :
      let r : Digit := ⟨s.val,by omega⟩
      frontFrom v r=profile (u (.head none (sense r))) := bothHeads h s
  have rest (s : Fin 3) :
      let r : Digit := ⟨s.val,by omega⟩
      restFrom v r=back (u (.head none (sense r))) :=
    afterTake (h.1.2.2 s) (point (h.1.1 (sense ⟨s.val,by omega⟩) 0).1) (front s)
  have l := limited h
  refine ⟨Nat.le_trans l.take l.total,(front 0).trans (front 1).symm,
    (rest 0).trans (rest 1).symm,?_⟩
  intro s r
  exact pairedCuts (h.1.1 (sense ⟨s.val,by omega⟩) r) (by unfold Legal;dsimp;omega)
    (point (h.1.2.2 s).1) (front s) (rest s)

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Front
