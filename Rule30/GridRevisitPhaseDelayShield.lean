import Rule30.GridRevisitPhaseDelayRankField
import Rule30.GridRevisitPhaseWheelSync

/-!
An arbitrary finite starting computation can feed the mixed
read and opcode stock. The input is specified by its western
half-line at the starting date P. A guard of P+1 read pairs
rules out the two stationary words even before this date.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Delay.Shield
open HiddenFollow.Phase
open Tally (Section Placed shift)
open Wander (Cmd code)
open Ruler (frame)
open Routing.Sync (slide undo)
open Wheel.Hold (ready marker)
open Rate.Rank (finite combine)

def guard : Nat → List Cmd
  | 0 => []
  | n+1 => .bare::.bare::guard n

def program (P : Nat) (v : List Cmd) := code (guard (P+1)++v)
def stock (j : Int) (p : Nat) (v : List Section) : Row :=
  Tally.patch (fun i => if i<j then Wheel.Hold.idle (j-↑(Tally.width v)) (p+shift v) i
                   else (pair p).testBit (i-j).toNat) j p v
def shield (j : Int) (P : Nat) (v : List Cmd) := stock j 4 (program P v)

variable {x y : Row} {j i : Int} {p q P k : Nat} {u : List Section} {v : List Cmd}

theorem pure (h : Tap.Supply x j p) (n : Nat) :
    Placed x j p (List.replicate n .sample) := by
  induction n generalizing j p with
  | zero => trivial
  | succ n ih =>
    rw [List.replicate_succ]
    exact ⟨h.head,ih h.tail⟩

theorem reps (u : List Section) (n : Nat) :
    Tally.width (u++List.replicate n .sample)=Tally.width u+1194*n := by
  induction u with
  | nil =>
    simp only [List.nil_append,Tally.width,Nat.zero_add]
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ,Tally.width,ih,Section.size];omega
  | cons a u ih => rw [List.cons_append,Tally.width,Tally.width,ih,Nat.add_assoc]

theorem laid (j : Int) (p : Nat) (u : List Section) (n : Nat) :
    Placed (stock j p u) j p (u++List.replicate n .sample) := by
  apply combine (Tally.installed _ _ _ _)
  apply (pure (ready _ _) n).congr
  intro i l
  rw [Tally.untouched _ _ _ _ _ (.inl l),if_pos (by omega)]

theorem installed (j : Int) (P : Nat) (v : List Cmd) :
    Placed (shield j P v) j 4 (code (guard (P+1)++v)++[.sample]) :=
  laid j 4 (program P v) 1

theorem excluded (l : i+16<j) (p : Nat) (u : List Section) (b : Bool) :
    ¬Scan.Mark (stock j p u) i b := by
  exact Wander.dark (laid j p u (j-i).toNat) l (by rw [reps];omega) b

theorem agrees (a : Placed x j p u) (b : Placed y j p u)
    (l : j-↑(Tally.width u)≤i) (e : i<j) : x i=y i := by
  induction u generalizing j p with
  | nil => rw [Tally.width] at l;omega
  | cons c u ih =>
    rw [Tally.width] at l
    by_cases g : i<j-↑c.size
    · exact ih a.2 b.2 (by omega) g
    let z := (i-(j-↑c.size)).toNat
    rw [show i=j-↑c.size+↑z by unfold z;omega,a.1 z (by unfold z;omega),b.1 z (by unfold z;omega)]

theorem step (p q : Nat) (a : (p+1)%34=q%34) (l : i<j) (u : List Section) :
    slide (stock j p u) 1 i=stock (j+1) q u (i+1) := by
  have b : Border (stock j p u) j p := by
    refine ⟨pair p,?_,?_⟩
    · intro n _
      rw [stock,Tally.untouched _ _ _ _ _ (.inr (by omega)),if_neg (by omega),
        show (j+↑n-j).toNat=n by omega]
    have m := (by decide : ∀r : Fin 34,eff (pair r.val)=pair r.val) ⟨p%34,by omega⟩
    simpa only [pair,Nat.mod_mod] using m
  let n := (j-i).toNat
  have z := (laid j p u n).wait (t:=1) (q:=q)
    (by intro r h;rw [show r=0 by omega,Ruler.origin];exact b) a
  have w : Placed (fun r => stock (j+1) q u (r+1)) j q (u++List.replicate n .sample) := by
    have g := finite (k:= -1) (y:=fun r => stock (j+1) q u (r+1)) (q:=q)
      (laid (j+1) q u n) rfl (by intro r _ _;dsimp only;rw [show r+-1+1=r by omega])
    rwa [show j+1+-1=j by omega] at g
  exact agrees z w (by rw [reps];unfold n;omega) l

theorem guard_code (n : Nat) : code (guard n)=List.replicate (2*n) .sample := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega,List.replicate_succ,List.replicate_succ,←ih]
    rfl

theorem guard_width (n : Nat) : Tally.width (code (guard n))=2388*n := by
  have z := reps [] (2*n)
  rw [List.nil_append,Tally.width] at z
  rw [guard_code,z]
  omega

theorem pulse (j : Int) (p P : Nat) (v : List Cmd) (k : Nat) (l : k≤P) :
    ∃m : Int, j-199*↑(k+1:Nat)≤m ∧ m+3≤j-199*↑k ∧
    Routing.Sync.Mark (stock j p (program P v)) m := by
  obtain ⟨b,h,q,f⟩ := marker p k
  have a : Placed (stock j p (program P v)) j p (code (guard (P+1))) := by
    have z : Placed (stock j p (program P v)) j p (program P v) := Tally.installed _ _ _ _
    rw [program,(Wander.algebra true (guard (P+1)) v).2.2.2.2.1] at z
    rw [program,(Wander.algebra true (guard (P+1)) v).2.2.2.2.1]
    exact Wander.take z
  have g : Placed (fun i => Wheel.Hold.idle 0 p (i-j)) j p (code (guard (P+1))) := by
    rw [guard_code]
    have d := finite (k:=j) (y:=fun i => Wheel.Hold.idle 0 p (i-j)) (q:=p)
      (pure (ready 0 p) (2*(P+1))) rfl (by intro r _ _;dsimp only;rw [Int.add_sub_cancel])
    rwa [Int.zero_add] at d
  have e (i : Int) (w : b≤i) (z : i≤b+2) :
      stock j p (program P v) (i+j)=Wheel.Hold.idle 0 p i := by
    have d := agrees (i:=i+j) a g (by rw [guard_width];omega) (by omega)
    rwa [Int.add_sub_cancel] at d
  refine ⟨b+j,by omega,by omega,?_⟩
  rw [Routing.Sync.Mark,e b (by omega) (by omega),
    show b+j+1=b+1+j by omega,e (b+1) (by omega) (by omega),
    show b+j+2=b+2+j by omega,e (b+2) (by omega) (by omega)]
  exact f

theorem rewind (h : ∀r,r<j → run x k r=shield j P v r) (l : k≤P) :
    ∀r,r<j-200*↑k → x r=stock (j-↑k) (4+33*k) (program P v) r := by
  induction k generalizing x with
  | zero => simpa [run,shield] using h
  | succ k ih =>
    rw [Nat.add_comm k 1,run_add] at h
    have a := ih h (by omega)
    obtain ⟨m,b,c,g⟩ := pulse (j-↑k) (4+33*k) P v k (by omega)
    let y := stock (j-↑(k+1:Nat)) (4+33*(k+1)) (program P v)
    have z (i : Int) (w : i<m+2) :
        slide y 1 i=stock (j-↑k) (4+33*k) (program P v) (i+1) := by
      have q := step (4+33*(k+1)) (4+33*k) (by omega)
        (j:=j-↑(k+1:Nat)) (i:=i) (by omega) (program P v)
      rwa [show j-↑(k+1:Nat)+1=j-↑k by omega] at q
    have e (i : Int) (w : i<m-1+3) : slide x 1 i=slide y 1 i := by
      rw [z i (by omega),slide,Int.natCast_one]
      exact a _ (by omega)
    have u : Routing.Sync.Mark (slide y 1) (m-1) := by
      rw [Routing.Sync.Mark,z _ (by omega),z _ (by omega),z _ (by omega),Int.sub_add_cancel,
        show m-1+2+1=m+2 by omega]
      exact g
    intro r o
    have d : Routing.Sync.Strip (slide y 1) (slide x 1) (slide y 1) r (m-1+3) :=
      ⟨e,fun i _ t => e i t⟩
    exact (undo d u (by omega)).same _ (by omega)

theorem early (h : ∀r,r<j → run x P r=shield j P v r)
    (s : i+16+↑(200*P:Nat)<j) (t : Nat) (l : t<P) (b : Bool) :
    ¬Scan.Mark (run x t) i b := by
  have e : ∀r,r<j → run (run x t) (P-t) r=shield j P v r := by
    rw [←run_add,Nat.add_sub_of_le (by omega)]
    exact h
  intro y
  apply excluded (i:=i) (j:=j-↑(P-t:Nat)) (by omega) (4+33*(P-t)) (program P v) b
  intro r z
  rw [←rewind e (by omega) _ (by omega)]
  exact y r z

def cutoff (j : Int) (P : Nat) (v : List Cmd) := j-↑P-↑(Tally.width (program P v))
def initial (P : Nat) (v : List Cmd) := 4+33*P+shift (program P v)

theorem deep (j : Int) (P : Nat) (v : List Cmd) : cutoff j P v≤j-200*↑P := by
  have e : Tally.width (program P v)=2388*(P+1)+Wander.space v := by
    rw [program,(Wander.sizes _).1,(Wander.algebra true _ _).1,←(Wander.sizes _).1,guard_width]
  unfold cutoff
  omega

theorem far (h : ∀r,r<j → run x P r=shield j P v r) (r : Int) (l : r<cutoff j P v) :
    x r=Tap.background (initial P v) (cutoff j P v-1-r).toNat := by
  have e := deep j P v
  rw [rewind h (Nat.le_refl _) r (by omega),stock,Tally.untouched _ _ _ _ _ (.inl l),
    if_pos (by omega),Wheel.Hold.idle,if_pos (by unfold cutoff at l;omega)]
  rfl

theorem periodic (h : ∀r,r<j → run x P r=shield j P v r) (r : Int) (l : r<cutoff j P v) :
    x (r-40596)=x r := by
  rw [far h _ (by omega),far h _ l,
    show (cutoff j P v-1-(r-40596)).toNat=(cutoff j P v-1-r).toNat+40596 by omega,
    Tap.periodic]

end Rule30.Grid.Revisit.PhaseCounter.Delay.Shield
