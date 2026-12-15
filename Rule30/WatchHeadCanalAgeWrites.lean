import Rule30.WatchHeadCanalAgeCell
import Rule30.WatchHeadCanalTwice

/-! A fixed table with k earlier misses at the marked phase
and k+1 actual nonempty appends. All earlier command times are
independent of the last bit. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Age.Writes
open Compass.Pulse (Word)

def prog : CTS.Program := ⟨2,by decide,fun i => if i.val=0 then [false] else [true]⟩
def goal : Plan.Target := ⟨prog,⟨1,by decide⟩,2,by decide,by
  intro i
  change (if i.val=0 then [false] else [true]).length≤2
  split <;> decide⟩

def prior : Nat → Word
  | 0 => [true]
  | k+1 => true::false::prior k

def tape (k : Nat) (b : Bool) := prior k++[b]
def source (k : Nat) (b : Bool) := CTS.initial prog (tape k b)

def count (s : CTS.Config prog) : Nat → Nat
  | 0 => 0
  | i+1 => (if s.tape.head?=some true ∧ prog.rules s.phase≠[] then 1 else 0)+
      count (CTS.next s) i

def last (v : Word) : CTS.Config prog := ⟨goal.mark,v⟩

theorem width (k : Nat) : (prior k).length=2*k+1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [prior,List.length_cons,List.length_cons,ih];omega

theorem trace (k : Nat) (v : Word) :
    let s := CTS.initial prog (prior k++v)
    iterateSource CTS.next s (2*k+1)=last (v++List.replicate (k+1) false) ∧
    count s (2*k+1)=k+1 ∧
    ∀ i<2*k+1, ¬goal.marked (iterateSource CTS.next s i) := by
  induction k generalizing v with
  | zero =>
    refine ⟨rfl,rfl,?_⟩
    intro i h
    rw [show i=0 by omega]
    exact fun g => (by decide : (0:Nat)≠1) (congrArg Fin.val g.1)
  | succ k ih =>
    intro s
    have e : CTS.next (CTS.next s)=CTS.initial prog (prior k++(v++[false])) := by
      simp [s,prior,CTS.initial,CTS.next,prog,List.append_assoc]
    obtain ⟨u,r,q⟩ := ih (v++[false])
    rw [show 2*(k+1)+1=2*k+1+1+1 by omega]
    refine ⟨?_,?_,?_⟩
    · rw [iterateSource,iterateSource,e,u,List.append_assoc,List.replicate_succ (n:=k+1)]
      rfl
    · rw [count,count,e,r]
      change 1+(0+(k+1))=_
      omega
    intro i h
    cases i with
    | zero => exact fun g => (by decide : (0:Nat)≠1) (congrArg Fin.val g.1)
    | succ i =>
      cases i with
      | zero => exact fun g => Bool.false_ne_true (Option.some.inj g.2)
      | succ i =>
        rw [iterateSource,iterateSource,e]
        exact q i (by omega)

theorem target (k : Nat) (b : Bool) :
    Halts CTS.next goal.marked (source k b) ↔ b=true := by
  obtain ⟨e,_,h⟩ := trace k [b]
  constructor
  · rintro ⟨i,m⟩
    by_cases a : i<2*k+1
    · exact False.elim (h i a m)
    change goal.marked (iterateSource CTS.next (CTS.initial prog (prior k++[b])) i) at m
    rw [show i=2*k+1+(i-(2*k+1)) by omega,Latch.Scan.add,e] at m
    cases b
    · have q (s : CTS.Config prog) (j : Nat) (l : true∉s.tape) :
          ¬goal.marked (iterateSource CTS.next s j) := by
        induction j generalizing s with
        | zero => exact fun r => l (List.mem_of_mem_head? r.2)
        | succ j ih =>
          apply ih
          rw [CTS.next]
          split
          · exact l
          rename_i a v t
          simp [t] at l
          cases a <;> simp_all
      exact False.elim (q _ _ (by simp [last]) m)
    rfl
  rintro rfl
  refine ⟨2*k+1,?_⟩
  rw [source,tape,e]
  exact ⟨rfl,rfl⟩

def slot (n k : Nat) := Pair.unit prog n (prior k) 0

theorem result (n k : Nat) (b : Bool) :
    let s := slot n (k+1)
    let w := tape (k+1) b
    let c := s.clock w
    Run prog c 0 (2*(k+1)+1) s.u ∧
    count (source (k+1) b) (2*(k+1)+1)=k+2 ∧
    (Watched.alarm.eventually c.x ↔ Halts CTS.next goal.marked (source (k+1) b)) ∧
    (Watched.alarm.eventually c.x ↔ c.Mark 2 1 (c.row s.u)) ∧
    (∀ u, Watched.alarm.eventually (trial (run c.x s.time) (s.base+31) u) ↔ u=true) := by
  intro s w c
  have h : 2≤(prior (k+1)).length := by rw [width];omega
  have e := Pair.path prog n (prior (k+1)) [] b
  rw [width] at e
  have q := Pair.live prog n (prior (k+1)) [] b h
  have g : phase goal.prog (3*(prior (k+1)).length)=goal.mark := by
    apply Fin.ext
    change (3*(prior (k+1)).length)/3%2=1
    rw [width]
    omega
  exact ⟨e,(trace (k+1) [b]).2.1,q.2.2.1.trans (target _ _).symm,
    Pair.qualified n _ [] b goal g h,q.2.2.2.2⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Age.Writes
