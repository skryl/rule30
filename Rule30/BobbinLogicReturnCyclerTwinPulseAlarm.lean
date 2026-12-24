import Rule30.BobbinLogicReturnCyclerTwinPulseShield
import Rule30.BobbinLogicReturnCyclerRelayHeadPattern

/-! An input-independent word in the chronological head-bit stream.
No phase, program depth or register location is given to the observer. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Pulse.Reload
open Action (act below rep)
open HiddenTile.Ivy.Fifo (Word line)
open Reel (ticks)
open Drift (Sends)
open Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Relay.Choice.Head
  (log logJoin audit logged Sees labels record)
set_option Elab.async false
set_option maxRecDepth 6000
set_option maxHeartbeats 1600000

theorem Track.all {p q w : Tape} (h : Track p w q) (d : Digit) :
    safe (audit (p++[d]) w) := by
  induction p generalizing q w with
  | nil =>
    cases q
    · rw [List.nil_append,audit,audit,List.append_nil]
      exact h
    contradiction
  | cons x p ih =>
    cases q
    · contradiction
    rw [List.cons_append,audit]
    exact h.1.join (ih h.2.2)

def loadedSafe (w : Word) (i : Nat) := safe (log w 0 (stamp w i))

theorem inspectFrame {w : Word} {i n : Nat} {u v : Tape} {b : Bool} {q : Digit}
    (s : loadedSafe w i) (g : read w (stamp w i)=frame n u) (a : armed n b)
    (h : Sends (path b 1) u (path b q) v) (r : Track (firstFour b) u (firstFour b)) :
    loadedSafe w (i+5) ∧ read w (stamp w (i+5))=⟨q,v⟩ := by
  have j : Sends (path b q) (rep token n) [1,1,1,1,q] [] := by
    rw [path,←show 1+phase n=headPhase b from a]
    exact (Sends.row (balance n)).thenRun (Sends.empty [1,1,1,q])
  have k : (1+phase n)::act (u ++ rep token n) (path b 1)=path b 1 ++ [q] := by
    rw [(h.join j).1,show 1+phase n=headPhase b from a]
    rfl
  constructor
  · rw [loadedSafe,show (5:Nat)=(path b 1).length from rfl,logged g k]
    exact s.join ((r.join (limitTrain a)).all 1)
  rw [Fifo.exact,turns.add,←Fifo.exact,g]
  exact finish a h

theorem untilExit {n m : Nat} {xs : List Pair} (h : Reads n xs m) (w : Word) (i : Nat)
    (s : loadedSafe w i) (g : read w (stamp w i)=frame n (stack (release answer) xs)) :
    loadedSafe w (i+5*xs.length) := by
  induction h generalizing i with
  | empty => exact s
  | @next n m b x xs a _ ih =>
    have z := inspectFrame s g a (ready b x (stack (release answer) xs))
      (limitGate b x (stack (release answer) xs))
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm (5*xs.length),←Nat.add_assoc]
    exact ih (i+5) z.1 z.2

theorem clearStart {m : Nat} {xs : List Pair} {b : Bool} (h : Reads 0 xs m) (a : armed m b) :
    loadedSafe (literal xs answer) (5*xs.length+5) := by
  let w := literal xs answer
  have g : read w (stamp w 0)=frame 0 (stack (release answer) xs) := loaded xs answer
  have s := untilExit h w 0 empty g
  rw [Nat.zero_add] at s
  have f : read w (stamp w (5*xs.length))=frame m (release answer) := by
    rw [Fifo.exact]
    unfold w
    rw [loaded,follow h]
  have p : Sends (path b 1) (release answer) (path b (answer b).write) (answer b).ones := by
    have e := (produce b answer).join (steer b (displacement answer))
    rw [displacement,Drift.arrive,List.append_nil] at e
    exact e
  exact (inspectFrame s f a p (limitRelease b)).1

def marker : Word := children (ticks 0 21 ++ ticks 2 21)

theorem width : marker.length=210 := by decide +kernel

theorem measured (p : Digit) :
    (scan p marker).ones=ticks p 21 ++ ticks (p+1) 21 := by
  have f (q d i : Digit) (h : send q [d]=⟨q,[i]⟩) (n : Nat) :
      send q (ticks d n)=⟨q,ticks i n⟩ := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change send q ([d]++ticks d n)=_
      rw [send.append,h,ih]
      rfl
  change (send p (ticks 0 21 ++ ticks 2 21)).ones=_
  rw [send.append,f p 0 p (by rw [send.cons];rfl),f p 2 (p+1) (by rw [send.cons];rfl)]
  rfl

theorem blocked (d : Digit) (h : d≠1 ∧ d≠3) (n k : Nat) (g : 20<k+n+1) :
    gap k (ticks d (n+1))=none := by
  induction n generalizing k with
  | zero =>
    change gap k (d::[])=_
    rw [gap,if_neg (by simp [h.1,h.2]),if_neg (by omega)]
  | succ n ih =>
    change gap k (d::ticks d (n+1))=_
    rw [gap,if_neg (by simp [h.1,h.2])]
    split
    · exact ih _ (by omega)
    rfl

theorem fail (p : Digit) (k : Nat) : gap k (scan p marker).ones=none := by
  have h : (p≠1 ∧ p≠3) ∨ (p+1≠1 ∧ p+1≠3) :=
    (show ∀d : Digit,(d≠1 ∧ d≠3) ∨ (d+1≠1 ∧ d+1≠3) by decide) _
  rw [measured,gapJoin]
  rcases h with e|e
  · rw [blocked p e 20 k (by omega)]
    rfl
  cases gap k (ticks p 21) with
  | none => rfl
  | some l => exact blocked (p+1) e 20 l (by omega)

theorem forbidden (w : Word) (t z : Nat) (h : safe (log w 0 z))
    (seen : Sees w t marker) (u : t+marker.length≤z) : False := by
  have r := (labels (x:=marker) (y:=[]) (w:=w) (s:=t) (by simpa using seen)).1
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le u
  obtain ⟨n,_,e⟩ := h
  rw [logJoin,logJoin,Nat.zero_add,r,gapJoin,gapJoin] at e
  cases g : gap 10 (log w 0 t) <;> simp [g,fail] at e

theorem afterRelease {m : Nat} {xs : List Pair} {b : Bool} (h : Reads 0 xs m)
    (a : armed m b) (t : Nat) (r : Sees (literal xs answer) t marker) :
    stamp (literal xs answer) (5*xs.length+5)<t+marker.length :=
  Nat.lt_of_not_le (forbidden _ _ _ (clearStart h a) r)

theorem lives (i : Nat) : turns (answer false) i=answer false := by
  induction i with
  | zero => rfl
  | succ i ih => rw [turns,ih];rfl

theorem absent {m : Nat} {xs : List Pair} (h : Reads 0 xs m) (a : armed m false)
    (t : Nat) : ¬Sees (literal xs answer) t marker := by
  let w := literal xs answer
  let d := 5*xs.length+5
  let atRow (i : Nat) := stamp w (d+i)
  have f (i : Nat) : read w (atRow i)=⟨4,[1]⟩ := (continues h a answer i).trans (lives i)
  have r (i : Nat) : safe (log w 0 (atRow i)) ∧ i≤atRow i := by
    induction i with
    | zero => exact ⟨clearStart h a,Nat.zero_le _⟩
    | succ i ih =>
      have k : (4:Digit)::act [1] [4]=[4]++[4] := rfl
      have j := logged (f i) k
      have g : safe (audit [4] [1]) := ⟨0,by decide,rfl⟩
      have e : (line source w (atRow i))≠[] := by
        intro e
        have z := f i
        rw [read,e,scan] at z
        have impossible : ([] : Tape)=[1] := congrArg State.ones z
        contradiction
      have u : atRow i < atRow (i+1) := by
        change atRow i < stamp w (d+i+1)
        rw [stamp]
        exact Nat.lt_add_of_pos_right (List.length_pos_iff.mpr e)
      exact ⟨j.symm ▸ ih.1.join g,by omega⟩
  obtain ⟨k,l⟩ := r (t+marker.length)
  exact fun s => forbidden w t _ k s l

theorem repeated (q d i : Digit) (h : send q [d]=⟨q,[i]⟩) (n : Nat) :
    send q (ticks d n)=⟨q,ticks i n⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change send q ([d]++ticks d n)=_
    rw [send.append,h,ih]
    rfl

def pairRow (q x y : Digit) := State.mk q (ticks x 21 ++ ticks y 21)

theorem pairStep (q x y a b : Digit) (g : send q [x]=⟨q,[a]⟩) (e : send q [y]=⟨q,[b]⟩) :
    turn (pairRow q x y)=pairRow q a b := by
  change send q (ticks x 21 ++ ticks y 21)=_
  rw [send.append,repeated q x a g,repeated q y b e]
  rfl

theorem fired : turn (answer true)=pairRow 1 0 2 := by
  change send 0 ((ticks 0 21 ++ ticks 1 21) ++ [3])=_
  have h : send 0 (ticks 0 21 ++ ticks 1 21)=pairRow 0 0 2 := pairStep 0 0 1 0 2 rfl rfl
  rw [send.append,h,pairRow,show send 0 [3]=⟨1,[]⟩ from rfl,pre,List.append_nil]
  rfl

theorem moveThree (q : Digit) : send q (ticks 3 21)=⟨q+1,[]⟩ := by
  rw [show ticks 3 21=Drift.shifts 21 from Scan.tickMap 3 _,Drift.moved]
  rfl

theorem spent : turns (answer true) 5=⟨3,[]⟩ := by
  have r : turn (pairRow 1 3 2)=⟨2,ticks 3 21⟩ := by
    change send 1 (ticks 3 21 ++ ticks 2 21)=_
    rw [send.append,moveThree,show (1:Digit)+1=2 from rfl,repeated 2 2 3 rfl]
    rfl
  change turn (turn (turn (turn (turn (answer true)))))=_
  rw [fired,pairStep 1 0 2 1 2 rfl rfl,pairStep 1 1 2 3 2 rfl rfl,r]
  exact moveThree 2

theorem present {m : Nat} {xs : List Pair} (h : Reads 0 xs m) (a : armed m true) :
    Sees (literal xs answer) (stamp (literal xs answer) (5*xs.length+5+1+1)) marker := by
  apply record (y:=[])
  have q := raw h a answer 1
  dsimp only at q
  rw [q,show turns (answer true) 1=pairRow 1 0 2 from fired,List.append_nil]
  rfl

theorem recognizes {m : Nat} {xs : List Pair} {b : Bool} (h : Reads 0 xs m) (a : armed m b) :
    (∃t,Sees (literal xs answer) t marker) ↔ b=true := by
  cases b
  · exact ⟨fun ⟨t,r⟩ => (absent h a t r).elim,fun g => by contradiction⟩
  exact ⟨fun _ => rfl,fun _ => ⟨_,present h a⟩⟩

theorem halts {m : Nat} {xs : List Pair} {b : Bool} (h : Reads 0 xs m) (a : armed m b) :
    (∃t,Sees (literal xs answer) t marker) ↔ ∃t,line source (literal xs answer) t=[] := by
  rw [recognizes h a,empties h a]
  cases b
  · constructor
    · intro e
      contradiction
    rintro ⟨n,g⟩
    rw [lives] at g
    contradiction
  exact ⟨fun _ => ⟨5,by rw [spent]⟩,fun _ => rfl⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Pulse.Reload
