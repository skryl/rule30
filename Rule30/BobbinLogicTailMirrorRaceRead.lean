import Rule30.BobbinLogicTailMirrorRaceStop

/-! Equal expiries hand every marker to the running age reader.
The two timers leave a short, exactly accounted-for suffix. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror.Release.Race
set_option Elab.async false

def suffix : Tape := [1,2,2,3,2,3,3,2,3]
def residue : Tape := [3,2,2,3,0]
def output (s : State) := pre s.ones (send s.write suffix)

theorem readout {w : Tape} (h : Over West w) (n : Nat) :
    turns (start w n n) (3*(n+1)+2)=output (watch (n+1) 1 w) := by
  rw [turns.add,coincide h]
  change turn (send 1 (_++_))=_
  rw [send.append,signal h]
  have g : send 1 (signalL++signalR.map lift)=⟨1,suffix⟩ := by rfl
  change turn (pre _ (send 1 (signalL++signalR.map lift)))=_
  rw [g]
  change send 1 (_++_)=_
  rw [send.append,collected]
  rfl

theorem prepared {w : Tape} (h : Over West w) (n : Nat) :
    turns (start w (idleAge n) (idleAge n)) (3*(idleAge n+1)+2)=
      ⟨0,w.map lit++residue⟩ := by
  rw [readout h,ready n h]
  rfl

def first (d : Digit) : Tape :=
  List.replicate ((d+4 : Digit).val) 0 ++ [2] ++ List.replicate (5-(d+4 : Digit).val) 0
def second (d : Digit) : Tape :=
  List.replicate ((d+2 : Digit).val) 3 ++ [0] ++ List.replicate (5-(d+2 : Digit).val) 3
def middle (s : State) := s.ones.flatMap second ++ List.replicate (s.write+4 : Digit).val 3
def marks (u : Tape) := u.flatMap first ++ [0]
def data (s : State) := marks (middle s)

theorem legal (s : State) : Over West (data s) := by
  apply Over.join
  · intro i h
    obtain ⟨d,_,e⟩ := List.mem_flatMap.mp h
    exact (show ∀d i,i∈first d → West i by decide +kernel) d i e
  exact (show ∀i,i∈[0] → West i by decide)

theorem active (s : State) : data s≠[] :=
  fun h => List.cons_ne_nil _ _ (List.append_eq_nil_iff.mp h).2

theorem stage (u : Tape) :
    send 0 ((marks u).map lit++residue)=⟨3,u++[3,3,3]⟩ := by
  induction u with
  | nil => rfl
  | cons d u ih =>
    rw [marks,List.flatMap_cons,List.append_assoc,←marks,List.map_append,
        List.append_assoc,send.append]
    have e := (show ∀i,send 0 ((first i).map lit)=⟨0,[i]⟩ by decide +kernel) d
    rw [e]
    exact congrArg (pre [d]) ih

theorem finish (s : State) : send 3 (middle s++[3,3,3])=s := by
  obtain ⟨p,u⟩ := s
  induction u with
  | nil => exact (show ∀d,send 3 (middle ⟨d,[]⟩++[3,3,3])=⟨d,[]⟩ by decide +kernel) p
  | cons d u ih =>
    change send 3 ((second d++u.flatMap second++_)++_)=_
    rw [List.append_assoc (second d),List.append_assoc (second d),send.append]
    have e := (show ∀i,send 3 (second i)=⟨3,[i]⟩ by decide +kernel) d
    rw [e]
    exact congrArg (pre [d]) ih

theorem launch (s : State) (n : Nat) :
    turns (start (data s) (idleAge n) (idleAge n)) (3*(idleAge n+1)+4)=s := by
  rw [show 3*(idleAge n+1)+4=3*(idleAge n+1)+2+2 by omega,turns.add,prepared (legal s)]
  change turn (send 0 ((marks (middle s)).map lit++residue))=_
  rw [stage]
  exact finish s

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror.Release.Race
