import Rule30.WatchWrite

/-!
Freely interleave fixed-cost loads with individual writes and tests.
The measured delay counts 100-tick intervals. A test of one always
reports on the following tick, including the final implicit test.
-/
namespace Rule30.Watched.Control.Store.Replay

open Gates (Op result)

inductive Task
  | gate (g : Op) (a b : Bool)
  | op (o : Instruction)
  deriving DecidableEq, Repr

def code : Task → List Nat
  | .gate g a b => block g a b
  | .op o => packet o

def ticks : Task → Nat
  | .gate _ _ _ => 29
  | .op _ => 1

def signal : Task → Bool → Bool
  | .gate _ _ _,_ => false
  | .op o,q => exit o q

def value : Task → Bool → Bool
  | .gate g a b,_ => result g a b
  | .op o,q => write o q

def transform : Task → Nat → Nat
  | .gate g a b,w => finish g w a b
  | .op o,w => update o w

def stream (tasks : List Task) := tasks.flatMap code

def total (tasks : List Task) := (tasks.map ticks).sum

def evaluate : List Task → Bool → Bool
  | [],q => q
  | t::ts,q => evaluate ts (value t q)

def perform : List Task → Nat → Nat
  | [],w => w
  | t::ts,w => perform ts (transform t w)

def proceeds : List Task → Bool → Prop
  | [],_ => True
  | t::ts,q => signal t q=false ∧ proceeds ts (value t q)

def when : List Task → Bool → Option Nat
  | [],q => if q then some 0 else none
  | t::ts,q => if signal t q then some 0
    else (when ts (value t q)).map (ticks t+·)

def launchTasks (ts : List Task) (w : Nat) := input (stream ts++probe) w

private theorem single_cost (t : Task) :
    (plan (code t)).length=100*ticks t := by
  cases t with
  | gate g a b => exact cost_block g a b
  | op o => simpa [assemble,ticks,code] using trace_length [o]

theorem total_cost (ts : List Task) :
    (plan (stream ts)).length=100*total ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    change (plan (code t++stream ts)).length=100*total (t::ts)
    rw [charge,single_cost,ih]
    simp [total,Nat.mul_add]

theorem instruction (t : Task) (cs : List Nat) {w : Nat} {q : Bool}
    (h : Held w q) (r : signal t q=false) :
    Held (transform t w) (value t q) ∧
    Gap (input (code t++cs) w) (100*ticks t) (input cs (transform t w)) := by
  cases t with
  | gate g a b => exact load g a b cs w
  | op o => exact apply_instruction o cs h r

theorem follow (ts : List Task) (cs : List Nat) {w : Nat} {q : Bool}
    (h : Held w q) (r : proceeds ts q) :
    Held (perform ts w) (evaluate ts q) ∧
    Gap (input (stream ts++cs) w) (100*total ts) (input cs (perform ts w)) := by
  induction ts generalizing w q with
  | nil => exact ⟨h,Gap.refl _⟩
  | cons t ts ih =>
    rw [proceeds] at r
    obtain ⟨a,b⟩ := instruction t (stream ts++cs) h r.1
    obtain ⟨c,d⟩ := ih a r.2
    rw [show stream (t::ts)=code t++stream ts by rfl,List.append_assoc,
      show total (t::ts)=ticks t+total ts by simp [total],Nat.mul_add]
    exact ⟨c,b.trans d⟩

theorem timing (ts : List Task) {w : Nat} {q : Bool} (h : Held w q) :
    match when ts q with
    | none => ¬ alarm.eventually (launchTasks ts w)
    | some i => First (launchTasks ts w) (100*i+1) := by
  induction ts generalizing w q with
  | nil =>
    cases q
    · exact skip h.value
    exact take h.value
  | cons t ts ih =>
    simp only [when,launchTasks,show stream (t::ts)=code t++stream ts by rfl,List.append_assoc]
    cases e : signal t q
    · obtain ⟨u,k⟩ := instruction t (stream ts++probe) h e
      have y := ih u
      cases a : when ts (value t q) <;> rw [a] at y
      · exact mt k.eventual.mp y
      rename_i i
      change First _ (100*(ticks t+i)+1)
      rw [Nat.mul_add,Nat.add_assoc]
      exact k.completes y
    cases t with
    | op o => exact report o _ h e
    | gate => cases e

theorem wall (ts : List Task) (w i : Nat) (hi : 1550*total ts+930≤i) :
    launchTasks ts w (-↑i)=ground 0 i := by
  let c := stream ts++probe
  have d : (plan c).length=100*total ts+60 := by
    rw [show c=stream ts++probe by rfl,charge,total_cost]
    rfl
  have hw : span (plan c)=155*(10*total ts+6) := by rw [span,d];omega
  have f := fixed (plan c) (by omega) (i-span (plan c))
  rw [Nat.sub_add_cancel (by omega)] at f
  change input c w _=_
  rw [input,launch,left,f,←wall_read,←wall_read]
  unfold Period.read
  congr 1
  apply Fin.ext
  simp only [Control.wall,List.length_ofFn]
  omega

end Rule30.Watched.Control.Store.Replay
