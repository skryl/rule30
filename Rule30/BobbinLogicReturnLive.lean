import Rule30.BobbinLogicReturnHistory

/-! The first high at a fixed sweep boundary rereads the rewritten
memory. Its actual binary appendant depends on the final population. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Stack.Memory
open HiddenTile.Ivy.Fifo (Word line tick table)
open Reel (ticks)
set_option Elab.async false

def probe : Banks := ⟨[0,3,3],[3,3,3],[]⟩
def tagged (w : Word) : Tape := w.map fun b => if b then 3 else 2

theorem firstPass (w : Word) : send 2 (text w)=⟨2,tagged w⟩ := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [text,List.map_cons,←text,send.cons,show next 2 (symbol b)=2 by cases b <;> rfl,ih]
    cases b <;> rfl

theorem idle (m : Nat) : send 0 (ticks 0 m)=⟨0,ticks 0 m⟩ := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change send 0 (0::ticks 0 m)=_
    rw [send.cons,show next 0 0=0 by rfl,ih]
    rfl

theorem first (w : Word) (m : Nat) :
    turn (layout probe (text w) m)=⟨0,0::(tagged w++ticks 0 m)⟩ := by
  change send 0 ([0,3,3]++text w++[3,3,3]++ticks 0 m++[])=_
  rw [List.append_nil,List.append_assoc,List.append_assoc,send.append]
  change pre [0] (send 2 (text w++([3,3,3]++ticks 0 m)))=_
  rw [send.append,firstPass]
  change pre [0] (pre (tagged w) (send 0 (ticks 0 m)))=_
  rw [idle]
  rfl

theorem shifts (w : Word) (p : Digit) :
    (send p (tagged w)).write=p+phase (w.count true) := by
  induction w generalizing p with
  | nil => exact (show ∀i : Digit,i=i+phase 0 by decide) p
  | cons b w ih =>
    rw [tagged,List.map_cons,←tagged,send.cons]
    change (send (next p (if b then 3 else 2)) (tagged w)).write=_
    rw [ih,List.count_cons]
    cases b
    · rfl
    change p+1+phase (w.count true)=p+phase (w.count true+1)
    rw [phase.add]
    exact (show ∀i j : Digit,i+1+j=i+(j+1) by decide) _ _

theorem second (w : Word) (m : Nat) :
    ∃v,turns (layout probe (text w) m) 2=⟨phase (w.count true),0::v⟩ := by
  rw [turns,turns,turns,first]
  change ∃v,send 0 (0::(tagged w++ticks 0 m))=_
  rw [send.cons,show next 0 0=0 by rfl,send.append]
  have s := shifts w 0
  rw [show 0+phase (w.count true)=phase (w.count true) from
    (show ∀i : Digit,0+i=i by decide) _] at s
  rw [s]
  have e (p : Digit) : (send p (ticks 0 m)).write=p := by
    rw [Action.translate,idle]
    exact (show ∀i : Digit,i+0=i by decide) _
  refine ⟨(send 0 (tagged w)).ones++(send (phase (w.count true)) (ticks 0 m)).ones,?_⟩
  unfold pre
  rw [e]
  rfl

def tape (n : Nat) (w : Word) (m : Nat) :=
  Energy.literal 0 (layout (steps probe n) (text w) m).ones

theorem done (s w : Word) (m : Nat) :
    let x := tape s.length w (events s m)
    Fifo.read x (stamp x (50*s.length))=layout probe (text (evolve w s)) m := by
  dsimp only
  rw [Fifo.exact,tape,Energy.install]
  exact whole _ _ _ _

theorem issued (s w : Word) (m : Nat) :
    let x := tape s.length w (events s m)
    let t := stamp x (50*s.length+3)
    let q := phase ((evolve w s).count true)
    phase t=q ∧ ∃u,line source x t=true::u ∧ line source x (t+1)=u++birth q := by
  let x := tape s.length w (events s m)
  let n := 50*s.length
  let v := evolve w s
  let t := stamp x (n+3)
  have h : Fifo.read x (stamp x n)=layout probe (text v) m := done s w m
  obtain ⟨a,g⟩ := second v m
  rw [Fifo.exact] at h
  have j : Fifo.read x (stamp x (n+2))=⟨phase (v.count true),0::a⟩ := by
    rw [Fifo.exact,turns.add,h,g]
  have e : phase t=phase (v.count true) := by
    rw [show t=stamp x ((n+2)+1) by rfl,stamp,←scan.write,←Fifo.read,j]
  have m : line source x t=true::[false,false,false,false]++children a := by
    rw [show t=stamp x ((n+2)+1) by rfl,stamp,produced,j];rfl
  refine ⟨e,_,m,?_⟩
  change line source x (t+1)=_++birth (phase (v.count true))
  have f : table source t=birth (phase (v.count true)) := congrArg birth e
  rw [HiddenTile.Ivy.Fifo.tick,m,f]
  rfl

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Stack.Memory
