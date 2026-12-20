import Rule30.BobbinLogicReturnWeightedAdd

/-! All unmatched residual stacks, all initial counts and all
proposed deposits enter an autonomous permanent regime. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Weighted
open Tail.Mirror (Over shift select fixed)
open Drift (Sends)
open Reel (ticks)
set_option Elab.async false

def Locked (p : Digit) (s : State) := s.write=p ∧ Over (Tail.Mirror.Safe p) s.ones ∧
    ∃d∈s.ones,d≠1

theorem Locked.live {p : Digit} {s : State} (h : Locked p s) (a : fixed p) :
    ¬drains s := by
  obtain ⟨k,g,d,z,_⟩ := h
  exact Tail.Mirror.live (p:=s.write) (by rwa [k]) (by rwa [k]) (List.ne_nil_of_mem z)

theorem repeatOK {P : Digit → Prop} {d : Digit} (h : P d) (n : Nat) :
    Over P (ticks d n) := by
  induction n with
  | zero => exact fun _ e => False.elim (by contradiction)
  | succ n ih =>
    apply Over.join (u:=[d]) _ ih
    simpa only [Over,List.mem_singleton,forall_eq] using h

theorem shifted (q : Digit) (n : Nat) (d : Digit) :
    (ticks d n).map (shift q)=ticks (shift q d) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (([d]++ticks d n).map (shift q))=[shift q d]++ticks (shift q d) n
    rw [List.map_append,ih];rfl

theorem westSafe (p : Digit) (u : Tape) : Over (Tail.Mirror.Safe p) (hide u) :=
  fun d l => (show ∀p d,Tail.Mirror.West d → Tail.Mirror.Safe p d by decide) p d (west u d l)

theorem eastSafe (p : Digit) (v : Tape) (a : fixed p) :
    Over (Tail.Mirror.Safe p) ((wrap v).map (shift p)) := by
  intro i h
  obtain ⟨d,l,rfl⟩ := List.mem_map.mp h
  exact (show ∀p d, fixed p → Tail.Mirror.East d → Tail.Mirror.Safe p (shift p d)
    by decide) p d a (east v d l)

theorem smaller (u v : Tape) (n m : Nat) :
    Locked 0 (turns (state (left false u) n (right true m v)) 2) := by
  rw [state,left,right,test,show select false true=0 by rfl,deposit,
    List.map_append,List.map_append,shifted]
  refine ⟨rfl,?_,2,?_,by decide⟩
  · change Over (Tail.Mirror.Safe 0)
      ((hide u++[2,2])++ticks 0 n++(ticks 0 m++[1,1,1,0,0]++(wrap v).map (shift 0)))
    refine ((Over.join (westSafe 0 u) ?_).join (repeatOK ?_ n)).join
      (((repeatOK ?_ m).join ?_).join (eastSafe 0 v (.inl rfl)))
    all_goals first | decide | unfold Over;decide
  exact List.mem_append.mpr (.inl (List.mem_append.mpr
    (.inl (List.mem_append.mpr (.inr (by decide))))))


def tail (m : Nat) := ticks 2 m ++ [0,0,0,0,3,3,3,0]
def born (m : Nat) := ticks 2 m ++ [1,1,1,1,4]

theorem pass (n : Nat) : Sends [1] (ticks 2 n) [1] (ticks 2 n) :=
  Reel.copies (by exact ⟨rfl,rfl⟩) n

theorem sendTail (m : Nat) : Sends [1] (tail m) [4] (born m) :=
  (pass m).join (by exact ⟨rfl,rfl⟩)

theorem stroke {u v : Tape} {p q : Digit} (e : Sends [p] u [q] v) : send p u=⟨q,v⟩ := by
  obtain ⟨g,h⟩ := e
  change (send p u).ones=v at h
  have f : (send p u).write=q := (List.cons.inj g).1
  rw [←f,←h]

theorem larger (u v : Tape) (n m : Nat) :
    Locked 4 (turns (state (left true u) n (right false m v)) 3) := by
  rw [show 3=2+1 by rfl,turns,state,left,right,test,show select true false=4 by rfl,
    deposit,List.map_append,List.map_append,shifted]
  have h := westSafe 4 u
  have j := eastSafe 4 v (.inr rfl)
  have e : Sends [4] (fixL true) [1] [0,0,0] := ⟨rfl,rfl⟩
  have x := (((Sends.row (Tail.Mirror.steady h)).join e).join (pass n)).join
    ((sendTail m).join (Sends.row (Tail.Mirror.steady j)))
  change Locked 4 (send 4 ((hide u++fixL true)++ticks 2 n++(tail m++(wrap v).map (shift 4))))
  rw [stroke x]
  refine ⟨rfl,?_,0,?_,by decide⟩
  · refine (((Tail.Mirror.closed (.inr rfl) h).join ?_).join (repeatOK ?_ n)).join
      (((repeatOK (d:=2) ?_ m).join ?_).join (Tail.Mirror.closed (.inr rfl) j))
    all_goals first | decide | unfold Over;decide
  exact List.mem_append.mpr (.inl (List.mem_append.mpr
    (.inl (List.mem_append.mpr (.inr (by decide))))))


end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Weighted
