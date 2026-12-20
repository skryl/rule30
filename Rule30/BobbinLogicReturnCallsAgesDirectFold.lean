import Rule30.BobbinLogicReturnCallsAgesDirectWord

/-! The words in a controller block may change literally, provided
that the next ordinary sweep makes them identical in every context.
Starting all checkpoints one sweep later absorbs the discrepancy. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Ages.Fold
open Drift (Sends)
open Action (act below)
open Tail
set_option Elab.async false
set_option maxRecDepth 12000

def Same (a b : Tape) := send 0 a=send 0 b

theorem state {a b : State} (q : a.write=b.write) (v : a.ones=b.ones) : a=b := by
  cases a
  cases b
  simp_all

variable {a b c d s t u x : Tape}

theorem Same.every (h : Same a b) (p : Digit) : send p a=send p b := by
  unfold Same at h
  apply state
  · rw [Action.translate,Action.translate b,h]
  change Branch.sec a p=Branch.sec b p
  rw [Normal.uniform,Normal.uniform b]
  exact congrArg (fun w : State => Normal.move p w.ones) h

theorem Same.join (h : Same a b) (k : Same c d) : Same (a++c) (b++d) := by
  unfold Same at h ⊢
  rw [send.append,send.append,h,k.every]

def SendsTo (s a t b : Tape) := act a s=t ∧ Same (below a s) b

theorem exactPath (h : Sends s a t b) : SendsTo s a t b := ⟨h.1,by rw [h.2];rfl⟩

theorem SendsTo.join (h : SendsTo s a t b) (k : SendsTo t c u d) :
    SendsTo s (a++c) u (b++d) := by
  constructor
  · rw [Action.append,h.1,k.1]
  rw [Action.below.product,h.1]
  exact h.2.join k.2

theorem marker {p q : Digit} (h : Sends (s++[p]) a (t++[q]) x) (m : s.length=t.length)
    (y : send p b=⟨q,x⟩) : SendsTo s a t b := by
  obtain ⟨e,f⟩ := h
  rw [Action.extend,Action.act,Action.act] at e
  rw [Action.below.append,Action.below,Action.below] at f
  have l : (act a s).length=t.length := by rw [Action.length,m]
  have z : act a s=t := by
    have r := congrArg (List.take t.length) e
    rw [List.take_left,←l,List.take_left] at r
    exact r
  rw [z] at e
  have g : send p (below a s)=send p b := by
    rw [y]
    exact state (List.cons.inj (List.append_cancel_left e)).1 f
  refine ⟨z,?_⟩
  apply state
  · have v := congrArg State.write g
    rw [Action.translate,Action.translate b] at v
    exact (show ∀i j k : Digit,i+j=i+k → j=k by decide) _ _ _ v
  change Branch.sec (below a s) 0=Branch.sec b 0
  rw [←show (0-p)+p=0 from (show ∀i : Digit,(0-i)+i=0 by decide) p,Normal.add,Normal.add b]
  exact congrArg (fun w : State => Normal.move (0-p) w.ones) g

def Works (q : Nat) (n : Direct.Mode → Nat) (c : Program) (f : Direct.Mode → Program) :=
  ∀m, SendsTo (Direct.output m q) c.middle (Direct.passive m q (n m)) (f m).middle ∧
    SendsTo (Direct.passive m q (n m)) c.last (Direct.exit m q) (f m).last

variable {q : Nat} {n : Direct.Mode → Nat} {c : Program} {f : Direct.Mode → Program}

theorem ofExact (h : Direct.Works q n c f) : Works q n c f :=
  fun m => ⟨exactPath (h m).1,exactPath (h m).2⟩

theorem folded (r : State) (d : Nat) :
    turns (turn r) d=turn (turns r d) := by
  change turns (turns r 1) d=turns r (d+1)
  rw [←turns.add,Nat.add_comm]

theorem run (h : Works q n c f) (m : Direct.Mode) (x y : Nat) :
    turns (turn (Tail.loaded c (Direct.count m x) y)) (81+q) =
      turn ⟨3,units (if m.isSome then x else 0) ++ (f m).middle ++
        Direct.spare m (n m) y ++ (f m).last⟩ := by
  obtain ⟨a,b⟩ := h m
  have z := (((exactPath (Direct.pop m q x)).join a).join
    (exactPath (Direct.push m q (n m) y))).join b
  have e := Scale.closes (p:=3) (q:=3) (i:=Direct.input m q)
    (a:=(Tail.loaded c (Direct.count m x) y).ones)
    (by rw [Tail.loaded,z.1];exact Direct.closed m q)
  rw [Direct.size] at e
  rw [folded]
  exact (congrArg turn e).trans (z.2.every 3)

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Ages.Fold
