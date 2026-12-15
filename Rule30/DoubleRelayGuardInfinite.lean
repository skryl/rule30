import Rule30.DoubleRelayGuardMotor

/-!
A single unmodified orbit supplies infinitely many repetitions.
At an arbitrary pass, changing just the newly written sign reverses
the decisions and the subsequent banks on every following pass.
-/
namespace Rule30.Two.Feedback.Five.OutPort
open Routing.Op Recurrent

abbrev Widths := Nat → Nat
def sequence (w : Widths) (i : Nat) := motor (w i)
def seed (w : Widths) (q : Bool) := Guarded.seed (sequence w) q
def stage (w : Widths) (q : Bool) (i : Nat) := Guarded.stage (sequence w) (seed w q) i
def time (w : Widths) (i : Nat) := Guarded.time (sequence w) i
def span (w : Widths) (i : Nat) := Guarded.width (sequence w) i
def site (w : Widths) (i : Nat) : Int := time w i-(span w i:Int)

theorem timeNext (w : Widths) (n : Nat) :
    time w (n+1)=time w n+(210+13*w n) := rfl

theorem spanNext (w : Widths) (n : Nat) :
    span w (n+1)=span w n+(307+22*w n) := rfl

theorem physicalStage (w : Widths) (q : Bool) (n : Nat) (j : Int) :
    stage w q n j=run (seed w q) (time w n) (j+site w n) := by
  rw [stage,Guarded.site]
  unfold time site;rw [Int.add_sub_assoc];rfl

def phase (q : Bool) (n : Nat) := q ^^ decide (n%2=1)

theorem phases (q : Bool) (n : Nat) : phase q (n+1)=(!phase q n) := by
  have e : decide ((n+1)%2=1)=(!decide (n%2=1)) := by
    apply Bool.eq_iff_iff.mpr;simp;omega
  rw [phase,phase,e];cases q <;> cases decide (n%2=1) <;> rfl

theorem value (w : Widths) (q : Bool) (n : Nat) :
    Guarded.value (sequence w) q n=phase q n := by
  induction n with
  | zero => rw [Guarded.value,phase];cases q <;> rfl
  | succ n ih => rw [Guarded.value,ih,phases];rfl

theorem sustained (w : Widths) (q : Bool) (n : Nat) :
    let x := stage w q n
    x 0=phase q n ∧ x 1=true ∧ Round (w n) x := by
  have a := (Guarded.execute (sequence w) q n).2
  rw [value] at a
  exact a

def Active (w : Widths) (n : Nat) (x : Row) :=
  LeftEq x (Guarded.tape (sequence w) n) ∧ x 1=true

variable {w : Widths} {q : Bool} {n i k : Nat} {x y : Row}

theorem Active.loaded (a : Active w n x) :
    LeftEq x (source (w n) (Guarded.tape (sequence w) (n+1))) :=
  a.1.trans (Guarded.supply (sequence w) n)

theorem active (w : Widths) (q : Bool) (n : Nat) : Active w n (stage w q n) :=
  ⟨(Guarded.execute _ _ _).1,(sustained w q n).2.1⟩

theorem Active.next (a : Active w n x) :
    let y := Guarded.after x (210+13*w n) (307+22*w n)
    Round (w n) x ∧ Active w (n+1) y ∧ y 0=(!x 0) := by
  obtain ⟨g,b,t,f⟩ := routed a.loaded a.2
  dsimp only;rw [alignedRound]
  exact ⟨g,⟨b,f⟩,t⟩

theorem Active.force (a : Active w n x) :
    let y := Guarded.after (toggle (close x) 4) (199+13*w n) (285+22*w n)
    Paid (w n) (changed x) ∧ changed x 0=x 0 ∧ Active w (n+1) y ∧ y 0=x 0 := by
  obtain ⟨g,e,b,t,f⟩ := edited a.loaded a.2
  have v : Guarded.after (toggle (close x) 4) 2 0=changed x := by
    funext j;simp [Guarded.after,Rotor.Front.shift,changed]
  dsimp only
  rw [show 199+13*w n=2+(197+13*w n) by omega,
    show 285+22*w n=0+(285+22*w n) by omega,← Guarded.after_after,v,alignedLoop]
  exact ⟨g,e,⟨b,f⟩,t⟩

/-- The edited row is in absolute coordinates. -/
def intervention (w : Widths) (q : Bool) (n : Nat) :=
  toggle (run (seed w q) (time w n+11)) (site w n-7)

def replay (w : Widths) (q : Bool) (n i : Nat) : Row := fun j =>
  run (intervention w q n) (time w (n+1+i)-(time w n+11)) (j+site w (n+1+i))

theorem relative (w : Widths) (q : Bool) (n : Nat) :
    intervention w q n=
      fun j => toggle (close (stage w q n)) 4 (j-(site w n-11)) := by
  have e : stage w q n=fun i => run (seed w q) (time w n) (i-(-site w n)) := by
    funext i;rw [physicalStage];congr 1;omega
  funext j
  unfold intervention
  rw [e,toggle,toggle,close,translate,run_add,
    show j-(site w n-11)-11-(-site w n)=j by omega]
  split <;> split <;> first | rfl | omega

theorem first (w : Widths) (q : Bool) (n : Nat) :
    replay w q n 0=Guarded.after (toggle (close (stage w q n)) 4)
      (199+13*w n) (285+22*w n) := by
  funext j
  rw [replay,relative,translate,Guarded.after,Rotor.Front.shift,Ruler.frame,Nat.add_zero,
    site,site,timeNext,spanNext]
  congr 1 <;> omega

theorem replayStep (w : Widths) (q : Bool) (n i : Nat) :
    let k := w (n+1+i)
    replay w q n (i+1)=Guarded.after (replay w q n i) (210+13*k) (307+22*k) := by
  have h : time w n+11≤time w (n+1+i) := by
    induction i with
    | zero => rw [Nat.add_zero,timeNext];omega
    | succ i ih => rw [← Nat.add_assoc,timeNext];omega
  have e : replay w q n i=fun j =>
      run (intervention w q n) (time w (n+1+i)-(time w n+11)) (j-(-site w (n+1+i))) := by
    funext j;rw [replay];congr 1;omega
  dsimp only
  funext j
  rw [e,Guarded.after,Rotor.Front.shift,Ruler.frame,translate,← run_add,replay,
    ← Nat.add_assoc,timeNext,site,site,timeNext,spanNext]
  congr 1 <;> omega

theorem persistent (w : Widths) (q : Bool) (n i : Nat) :
    let m := n+1+i
    let x := stage w q m
    let y := replay w q n i
    Active w m y ∧ y 0=(!x 0) ∧ Round (w m) y := by
  let m := n+1+i
  have h : Active w (n+1+i) (replay w q n i) ∧ replay w q n i 0=(!phase q (n+1+i)) := by
    induction i with
    | zero =>
      rw [Nat.add_zero,first,phases,Bool.not_not]
      obtain ⟨a,b⟩ := (active w q n).force.2.2
      exact ⟨a,b.trans (sustained w q n).1⟩
    | succ i ih =>
      obtain ⟨a,b⟩ := ih.1.next.2
      rw [replayStep,← Nat.add_assoc,phases]
      exact ⟨a,b.trans (congrArg Bool.not ih.2)⟩
  exact ⟨h.1,by rw [(sustained w q _).1];exact h.2,h.1.next.1⟩

theorem uniform (k n : Nat) :
    time (fun _ => k) n=n*(210+13*k) ∧ site (fun _ => k) n= -(n*(97+9*(k:Int))) := by
  have e : time (fun _ => k) n=n*(210+13*k) ∧ span (fun _ => k) n=n*(307+22*k) := by
    induction n with
    | zero => simp [time,span,Guarded.time,Guarded.width]
    | succ n ih => rw [timeNext,spanNext,ih.1,ih.2,Nat.succ_mul n (210+13*k),Nat.succ_mul n (307+22*k)];exact ⟨rfl,rfl⟩
  refine ⟨e.1,?_⟩
  rw [site,e.1,e.2,Int.natCast_mul,Int.natCast_mul,← Int.mul_sub,← Int.mul_neg]
  congr 1;omega

theorem periodic (k : Nat) :
    ∃ a r : Nat, 0<r ∧ a+r≤2^(420+26*k) ∧
      ∀ q j, j< -((307+22*k:Nat):Int)-a →
        seed (fun _ => k) q (j-r)=seed (fun _ => k) q j := by
  have e : Guarded.span (motor k)=420+26*k := by
    change max (307+22*k) (2*(210+13*k))=_;omega
  have a := Guarded.bounded (motor k)
  rw [e] at a;exact a

end Rule30.Two.Feedback.Five.OutPort
