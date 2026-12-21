import Rule30.BobbinLogicReturnCyclerRelayHeadStart
import Rule30.BobbinLogicReturnCyclerRelayHeadLocal

/-! An alarm at the command head, with no false startup event.
At each high on phase four, require highs on all phase-one commands
in the preceding fixed window. The window depends on k but neither
register input. There is no sweep counter in the observer. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Relay.Choice.Head
open HiddenTile.Ivy.Fifo (line Word)
open Reel (ticks)
open Drift (Sends)
set_option Elab.async false
set_option maxRecDepth 15000

def Four (w : Word) (t : Nat) :=
  phase t=4 ∧ (line source w t).head?=some true

def Bell (d : Nat) (w : Word) (t : Nat) :=
  cost w t (5*d)=d ∧ Four w (t+5*d)

def limit (k : Nat) := budget k false+budget k true+1

variable {k n : Nat} {b : Bool}

theorem afterLaunch (h : Hits k n b) {m t : Nat}
    (z : Bell (limit k) (seed k n m) t) :
    stamp (seed k n m) (launch k) < t+5*limit k := by
  let w := seed k n m
  have cap : cost w 0 (stamp w (launch k))<limit k := by
    unfold w
    rw [startup h,limit]
    cases b <;> omega
  by_cases u : stamp w (launch k)<t+5*limit k
  · exact u
  obtain ⟨x,g⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt u)
  rw [g,joinCost,joinCost w 0 t,Nat.zero_add,z.1] at cap
  omega

theorem found {w : Word} {s i : Nat} (h : Four w (s+i))
    (u : i<(line source w s).length) : 4 ∈ (Fifo.read w s).ones := by
  let x := line source w s
  have a : i<x.length := u
  have e := sweep (w:=w) (t:=s) (x:=x.take i) (y:=x.drop i)
    (List.take_append_drop _ _).symm
  have l : (x.take i).length=i := by rw [List.length_take,Nat.min_eq_left (Nat.le_of_lt a)]
  have f := h.2
  rw [l] at e
  rw [e] at f
  have ne : 0<(x.drop i).length := by rw [List.length_drop];omega
  change 4∈(Fifo.scan (phase s) x).ones
  rw [←List.take_append_drop i x,Fifo.scan.append,Fifo.scan.write,l,h.1,pre]
  cases r : x.drop i with
  | nil => rw [r] at ne;contradiction
  | cons c v =>
    rw [r] at f
    obtain rfl : c=true := Option.some.inj f
    exact List.mem_append_right _ (List.mem_cons_self ..)

theorem noFour (h : Hits k n false) (m t : Nat)
    (l : stamp (seed k n m) (launch k)≤t) : ¬Four (seed k n m) t := by
  let w := seed k n m
  let s (i : Nat) := stamp w (launch k+i)
  have a (i : Nat) : 4∉(Fifo.read w (s i)).ones ∧ (Fifo.read w (s i)).ones≠[] := by
    unfold w s
    rw [issued h,show cursor false=0 from rfl]
    have q (u : Digit) (z : u≠4) (r : Nat) : 4∉ticks u r := by
      induction r with
      | zero => simp [ticks,Action.rep]
      | succ r ih =>
        change 4∉u::ticks u r
        simp [ih,Ne.symm z]
    rcases quiet m i with e|e <;> rw [e,rod] <;>
      simp [q 1 (by decide) m,q 2 (by decide) m]
  have up (i : Nat) : s i<s (i+1) := by
    have z := (a i).2
    change s i<stamp w (launch k+i+1)
    rw [stamp]
    apply Nat.lt_add_of_pos_right
    apply List.length_pos_iff.mpr
    intro g
    rw [Fifo.read] at z
    change line source w (s i)=[] at g
    rw [g] at z
    exact z rfl
  intro g
  obtain ⟨i,c,d⟩ := interval s up l
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le c
  apply (a i).1 (found g _)
  change s i+r<s i+(line source w (s i)).length at d
  omega

theorem copies (m : Nat) :
    (children (ticks 1 m)).length=5*m ∧
    Fifo.scan 4 (children (ticks 1 m))=⟨4,ticks 1 m⟩ ∧
    (ticks 1 m).count 1=m := by
  have z : Sends [4] [1] [4] [1] := ⟨rfl,rfl⟩
  have e := Reel.copies z m
  have j := Scale.closes (p:=4) (q:=4) (i:=[4]) (a:=ticks 1 m) (by rw [e.1];rfl)
  rw [e.2] at j
  refine ⟨?_,j,?_⟩
  all_goals clear e j
  · induction m with
    | zero => rfl
    | succ m ih =>
      change (children (1::ticks 1 m)).length=_
      rw [children,List.flatMap_cons,List.length_append,←children,ih,
          show (birth 1).length=5 from rfl,Nat.mul_succ,Nat.add_comm]
  induction m with
  | zero => rfl
  | succ m ih =>
    change List.count 1 (1::ticks 1 m)=_
    simp [List.count_cons,ih]

theorem span {w : Word} {s m : Nat}
    (p : phase s=4) {y : Word} (e : line source w s=children (ticks 1 m)++y) :
    cost w s (5*m)=m ∧ phase (s+5*m)=4 ∧ ∃z, line source w (s+5*m)=y++z := by
  obtain ⟨l,g,f⟩ := copies m
  have a := spent e
  have b := Fifo.scan.write s (children (ticks 1 m))
  have z := sweep e
  rw [p,l,g] at b a
  rw [l] at z
  exact ⟨a.trans f,b.symm,_,z⟩

theorem sourcePrefix (h : Hits k n true) (m d N : Nat) :
    ∃t,N≤t ∧ phase t=4 ∧ ∃x,
      line source (seed k n m) t=children (ticks 1 d)++(birth 0++x) := by
  let w := seed k n m
  let j := N+d
  let s := stamp w (launch k+(3*j+1)+1)
  have z := issued h m (3*j+1)
  dsimp only at z
  change Fifo.read w _=turn (turns (rod 4 1 m 2) (3*j)) at z
  rw [moving,tick (show Sends [4] [1] [4] [1] from ⟨rfl,rfl⟩)] at z
  change Fifo.read w _=rod 4 1 (m+j) 0 at z
  have p : phase s=4 := by
    unfold s
    rw [stamp,←Fifo.scan.write]
    exact congrArg State.write z
  have f : line source w s=children (ticks 1 (m+N))++
      (children (ticks 1 d)++birth 0) := by
    unfold s
    rw [stamp,produced,z,image,body,show m+j=m+N+d by unfold j;omega,Reel.ticks_add,
      children,List.flatMap_append,List.append_assoc]
    rfl
  obtain ⟨_,q,v,g⟩ := span p f
  rw [List.append_assoc] at g
  exact ⟨s+5*(m+N),by omega,q,v,g⟩

theorem strikes (h : Hits k n true) (m d N : Nat) :
    ∃t,N≤t ∧ Bell d (seed k n m) t := by
  obtain ⟨s,l,q,v,g⟩ := sourcePrefix h m d N
  obtain ⟨a,c,r,o⟩ := span q g
  refine ⟨s,l,a,c,?_⟩
  rw [o]
  rfl

theorem exactAlarm (h : Hits k n b) (m : Nat) :
    (∃t,Bell (limit k) (seed k n m) t) ↔ b=true := by
  constructor
  · rintro ⟨t,g⟩
    cases b
    · exact (noFour h m _ (Nat.le_of_lt (afterLaunch h g)) g.2).elim
    · rfl
  · intro g
    subst b
    obtain ⟨t,_,v⟩ := strikes h m (limit k) 0
    exact ⟨t,v⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Relay.Choice.Head
