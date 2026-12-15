import Rule30.CompassBellApertureFiveCatalog
import Rule30.CompassBellApertureFiveView

/-!
Uniform physical implementation of every transformation of five states.
The body for a list of transformations executes in list order. The final
transformation may be a chosen acceptance predicate.
-/
namespace Rule30.Watched.Control.Motion.Quint.Maps

open Store

def body : Letter → Program
  | none => merge
  | some a => Quint.body a

theorem sizes (a : Letter) :
    width (body a)=12*jumps a ∧ time (body a)=30*jumps a+48 := by
  cases a with
  | none => exact merge_size
  | some s =>
    cases s
    · exact Quint.sizes .p
    · exact Quint.sizes .q
    · exact Quint.sizes .r

def emit (os : List Letter) := os.flatMap body

theorem lengths (os : List Letter) :
    width (emit os)=12*(os.map jumps).sum ∧
    time (emit os)=30*(os.map jumps).sum+48*os.length := by
  induction os with
  | nil => exact ⟨rfl,rfl⟩
  | cons a os ih =>
    obtain ⟨b,c,_⟩ := join (body a) (emit os) (fun _ => false) 0
    rw [show emit (a::os)=body a++emit os by simp [emit],
      b,c,ih.1,ih.2,(sizes a).1,(sizes a).2,List.map_cons,List.sum_cons,List.length_cons]
    omega

variable {x : Nat} {i : State}

theorem run_script (h : Holds x i) (os : List Letter) :
    legal (emit os) x=true ∧ Holds (result (emit os) x) (compute os i) := by
  induction os generalizing x i with
  | nil => exact ⟨rfl,h⟩
  | cons a os ih =>
    have u : legal (body a) x=true ∧ Holds (result (body a) x) (update a i) := by
      cases a with
      | none => exact merged h
      | some s =>
        have e := works h [s]
        simpa [script,calcState,body,update] using e
    obtain ⟨a₁,a₂⟩ := ih u.2
    obtain ⟨_,_,_,c,d⟩ := join (body a) (emit os) (fun _ => false) x
    rw [show emit (a::os)=body a++emit os by simp [emit],c,d,u.1,a₁]
    exact ⟨rfl,a₂⟩

def block (f : Map) := emit (compile f)

theorem block_size (f : Map) : width (block f)=4440 ∧ time (block f)=11820 := by
  have e := lengths (compile f)
  rw [(correct f).1,(correct f).2.1] at e
  exact e

theorem step_ok (h : Holds x i) (f : Map) :
    legal (block f) x=true ∧ Holds (result (block f) x) (f i) := by
  have e := run_script h (compile f)
  rw [(correct f).2.2] at e
  exact e

def text (fs : List Map) := fs.flatMap block

def eval (fs : List Map) (i : State) := fs.foldl (fun j f => f j) i

theorem append (fs gs : List Map) : text (fs++gs)=text fs++text gs := by
  simp [text]

theorem size (fs : List Map) :
    width (text fs)=4440*fs.length ∧ time (text fs)=11820*fs.length := by
  induction fs with
  | nil => exact ⟨rfl,rfl⟩
  | cons f fs ih =>
    obtain ⟨b,c,_⟩ := join (block f) (text fs) (fun _ => false) 0
    rw [show text (f::fs)=block f++text fs by simp [text],
      b,c,ih.1,ih.2,(block_size f).1,(block_size f).2,List.length_cons]
    omega

theorem run_ok (h : Holds x i) (fs : List Map) :
    legal (text fs) x=true ∧ Holds (result (text fs) x) (eval fs i) := by
  induction fs generalizing x i with
  | nil => exact ⟨rfl,h⟩
  | cons f fs ih =>
    obtain ⟨p,q⟩ := step_ok h f
    obtain ⟨c,d⟩ := ih q
    obtain ⟨_,_,_,a,b⟩ := join (block f) (text fs) (fun _ => false) x
    rw [show text (f::fs)=block f++text fs by simp [text],a,b,p,c]
    exact ⟨rfl,d⟩

theorem visits (h : Holds x i) (fs gs : List Map) (ops : List Instruction) :
    View (run (full (text (fs++gs)) x ops) (11820*fs.length))
      (12*(7880*(fs++gs).length+2)+4440*gs.length) (eval fs i) := by
  obtain ⟨u,v⟩ := run_ok h fs
  have p := checkpoint u v (text gs) ops
  rw [←append,(size fs).2,(size gs).1,(size (fs++gs)).2,
    show ∀ k : Nat, distance (11820*k)=12*(7880*k+2) by
      intro k; unfold distance Twelve.Guard.countFor; omega] at p
  exact p

def select (accept : State → Bool) : Map := fun i => if accept i then 1 else 0

def runList (fs : List Map) (x : Nat) := full (text fs) x []

def row (fs : List Map) (i : State) (accept : State → Bool) :=
  runList (fs++[select accept]) (word i)

def contact (n : Nat) := 248220*n+90

theorem tag (h : Holds x i) : Twelve.Tag x ((word i).testBit 3) := by
  have t : ∀ j : State, word j%2^13=Twelve.pattern ((word j).testBit 3) := by decide +kernel
  unfold Holds at h
  rw [Twelve.Tag,←t,←h]
  omega

theorem normal (h : Holds x i) (fs : List Map) :
    let b := (word (eval fs i)).testBit 3
    run (runList fs x) (contact fs.length) 2=b ∧
    if b then First (runList fs x) (contact fs.length+1)
    else ¬alarm.eventually (runList fs x) := by
  obtain ⟨a,t⟩ := run_ok h fs
  obtain ⟨p,g⟩ := deliver a (tag t) probe
  have d : Twelve.Guard.deadline (time (text fs))=contact fs.length := by
    rw [(size fs).2]
    unfold contact Twelve.Guard.deadline Twelve.Guard.countFor
    omega
  rw [d] at g
  dsimp only [runList,full]
  rw [show train [] probe=probe from rfl]
  refine ⟨by rw [g.eq];exact stored _ p,?_⟩
  cases e : (word (eval fs i)).testBit 3 <;> rw [e] at p
  · exact mt g.eventual.mp (Control.skip p.value)
  exact g.completes (n:=1) (Control.take p.value)

theorem initial (i : State) : Holds (word i) i :=
  (show ∀ j : State, word j%2^112=word j by decide +kernel) i

theorem reports (fs : List Map) (i : State) (accept : State → Bool) :
    let b := accept (eval fs i)
    run (row fs i accept) (contact (fs.length+1)) 2=b ∧
    if b then First (row fs i accept) (contact (fs.length+1)+1)
    else ¬alarm.eventually (row fs i accept) := by
  have t := normal (initial i) (fs++[select accept])
  have e : eval (fs++[select accept]) i=select accept (eval fs i) := by
    simp [eval]
  have r (j : State) : (word (select accept j)).testBit 3=accept j := by
    unfold select
    cases accept j <;> rfl
  rw [e,r,List.length_append,List.length_singleton] at t
  exact t

def code (fs : Code (List Map)) (i : Code State) (accept : State → Bool) : Encoding :=
  let m := fun w => text (fs w++[select accept])
  FeedRail.encoding (fun w => origin (m w)) (fun w => extent (m w) [])
    (fun w => driver (m w) []) (fun w => word (i w))

theorem installed (fs : Code (List Map)) (i : Code State)
    (accept : State → Bool) (w : List Bool) :
    (code fs i accept).row w=row (fs w) (i w) accept := by
  apply programmed (fun v => text (fs v++[select accept])) (fun v => word (i v)) (fun _ => [])
  rw [(size _).2];omega

theorem alarm_iff (fs : Code (List Map)) (i : Code State)
    (accept : State → Bool) (w : List Bool) :
    alarm.eventually ((code fs i accept).row w) ↔ accept (eval (fs w) (i w))=true := by
  rw [installed]
  have t := (reports (fs w) (i w) accept).2
  cases h : accept (eval (fs w) (i w)) <;> rw [h] at t
  · exact iff_of_false t (by decide)
  exact iff_of_true ⟨_,t.1⟩ rfl

end Rule30.Watched.Control.Motion.Quint.Maps
