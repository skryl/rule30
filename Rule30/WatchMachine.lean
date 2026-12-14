import Rule30.WatchTail

/-!
A finite list of commands. Each starts low and then stays high
for the indicated number of ticks. On exhaustion the controller
runs 5,3,5,3,... . The only exit is the same stationary 01.
-/
namespace Rule30.Watched.Control

def build (p : Rail) (x : Nat) : Row := fun i =>
  if i≤0 then p (-i).toNat else x.testBit (i-1).toNat

theorem left (p : Rail) (x i : Nat) : build p x (-↑i)=p i := by
  rw [build,if_pos (by omega),show (- -↑i:Int).toNat=i by omega]

theorem right (p : Rail) (x i : Nat) :
    build p x (1+↑i)=x.testBit i := by
  rw [build,if_neg (by omega),show ((1:Int)+↑i-1).toNat=i by omega]

theorem center (p : Rail) (x : Nat) : build p x 0=p 0 := left p x 0

theorem edge (p : Rail) (x : Nat) : build p x 1=x.testBit 0 := right p x 0

private theorem cancel (a b c : Bool) : localRule (localRule a b c) b c=a := by
  cases a <;> cases b <;> cases c <;> rfl

theorem one (y : Rail) (c : Bool) (x : Nat) (safe : c=false → x.testBit 0=false) :
    step (build (shove y c) x) = build y (tick c x) := by
  funext i
  by_cases le : i≤0
  · obtain ⟨k,rfl⟩ : ∃ k : Nat,i= -↑k := ⟨(-i).toNat,by omega⟩
    rw [step,show -↑k-(1:Int)= -↑(k+1:Nat) by omega,left,left,left]
    cases k with
    | zero =>
      rw [show -↑(0:Nat)+(1:Int)=1 by decide,edge]
      change localRule (localRule (y 0) c false) c (x.testBit 0)=y 0
      cases c with
      | false => rw [safe rfl,cancel]
      | true => simp [localRule]
    | succ k =>
      rw [show -↑(k+1:Nat)+(1:Int)= -↑k by omega,left]
      exact cancel (y (k+1)) (shove y c (k+1)) (shove y c k)
  obtain ⟨j,rfl⟩ : ∃ j : Nat,i=1+↑j := ⟨(i-1).toNat,by omega⟩
  rw [right,step,right,show (1:Int)+↑j+1=1+↑(j+1:Nat) by omega,right]
  cases j with
  | zero => rw [show (1:Int)+↑(0:Nat)-1=0 by decide,center,head,tick_zero]
  | succ k => rw [show (1:Int)+↑(k+1:Nat)-1=1+↑k by omega,right,tick_next]

/-- Exact travel between full rows, with a half-open exclusion of
false reports. -/
structure Gap (s : Row) (n : Nat) (t : Row) : Prop where
  eq : run s n=t
  silent : ∀ j<n, ¬ alarm.fires (run s j)

def First (s : Row) (t : Nat) := alarm.fires (run s t) ∧
  ∀ j<t, ¬ alarm.fires (run s j)

namespace Gap
variable {s t u : Row} {m n : Nat}

theorem trans (a : Gap s m t) (b : Gap t n u) : Gap s (m+n) u := by
  constructor
  · rw [run_add,a.eq,b.eq]
  intro j h
  by_cases lt : j<m
  · exact a.silent j lt
  rw [show j=m+(j-m) by omega,run_add,a.eq]
  exact b.silent _ (by omega)

theorem refl (s : Row) : Gap s 0 s := ⟨rfl,by intro j h;omega⟩

theorem report (a : Gap s m t) (b : alarm.fires t) : First s m :=
  ⟨by rw [a.eq];exact b,a.silent⟩

theorem completes (a : Gap s m t) (b : First t n) : First s (m+n) :=
  (a.trans (⟨rfl,b.2⟩ : Gap t n (run t n))).report b.1

theorem eventual (a : Gap s m t) : alarm.eventually s ↔ alarm.eventually t := by
  constructor
  · rintro ⟨j,b⟩
    have le : m≤j := Nat.le_of_not_lt fun h => a.silent j h b
    exact ⟨j-m,by rw [←a.eq,←run_add,Nat.add_sub_of_le le];exact b⟩
  rintro ⟨j,b⟩
  exact ⟨m+j,by rw [run_add,a.eq];exact b⟩

theorem single (y : Rail) (c : Bool) (x : Nat) (safe : c=false → x.testBit 0=false) :
    Gap (build (shove y c) x) 1 (build y (tick c x)) := by
  refine ⟨one _ _ _ safe,?_⟩
  intro j hj
  rw [show j=0 by omega,run,alarm_iff,center,head,edge]
  rintro ⟨h,k⟩
  exact Bool.false_ne_true ((safe h).symm.trans k)

end Gap

def high : Nat → Nat → Nat
  | 0,x => x
  | n+1,x => high n (tick true x)

def act (p x : Nat) := high p (tick false x)
def op (p : Nat) := false::List.replicate p true
def plan (cs : List Nat) := cs.flatMap op
def launch (cs : List Nat) (x : Nat) := build (tape (plan cs)) x

def focus : List Nat → Nat
  | [] => 5
  | p::_ => p

def rest : List Nat → List Nat
  | [] => [3]
  | _::ps => ps

private theorem forever : tape (plan [])=tape (op 5++plan [3]) := by
  have a := period 0
  change ground 0=shove (shove (shove (shove (shove (shove (shove (shove (shove
    (shove (ground 0) (clock 9)) (clock 8)) (clock 7)) (clock 6)) (clock 5))
    (clock 4)) (clock 3)) (clock 2)) (clock 1)) (clock 0)
  rw [←a,restore 9,restore 8,restore 7,restore 6,restore 5,restore 4,restore 3,
    restore 2,restore 1,restore 0];exact a

theorem expose (cs : List Nat) :
    tape (plan cs)=tape (op (focus cs)++plan (rest cs)) := by
  cases cs with
  | nil => exact forever
  | cons c cs => rfl

theorem gate (cs : List Nat) (x : Nat) :
    alarm.fires (launch cs x) ↔ x.testBit 0=true := by
  rw [alarm_iff,launch,expose,center,edge]
  exact ⟨fun h => h.2,fun h => ⟨rfl,h⟩⟩

private theorem masked (s : List Bool) (n x : Nat) :
    Gap (build (tape (List.replicate n true++s)) x) n (build (tape s) (high n x)) := by
  induction n generalizing x with
  | zero => exact Gap.refl _
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,tape,high,show n+1=1+n by omega]
    exact (Gap.single _ _ _ (by simp)).trans (ih _)

theorem jump (cs : List Nat) (x : Nat) (h : x.testBit 0=false) :
    Gap (launch cs x) (focus cs+1) (launch (rest cs) (act (focus cs) x)) := by
  rw [launch,expose,op,List.cons_append,tape,Nat.add_comm]
  exact (Gap.single _ _ _ (fun _ => h)).trans (masked _ _ _)

abbrev Source := List Nat × Nat
def advance (s : Source) : Source := (rest s.1,act (focus s.1) s.2)
def finished (s : Source) := s.2.testBit 0=true

def sim : Simulation advance finished alarm where
  Rel s r := r=launch s.1 s.2
  finish := by
    rintro s r rfl h
    exact ⟨0,(gate _ _).mpr h⟩
  advance := by
    rintro s r rfl h
    have g := jump s.1 s.2 (by simpa [finished] using h)
    exact ⟨_,Nat.succ_pos _,g.eq,g.silent⟩

theorem correct (cs : List Nat) (x : Nat) :
    alarm.eventually (launch cs x) ↔ Halts advance finished (cs,x) :=
  (sim.correct (show sim.Rel (cs,x) (launch cs x) from rfl)).symm

end Rule30.Watched.Control
