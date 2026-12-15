import Rule30.DoubleRelayFerryIndex

/-!
Every source state is observable at its own tick. At an increment the
new direction is taken from two present sites. The two current
amounts follow by counting the remaining rails and accounting for
the single increment still to execute.
-/
namespace Rule30.Two.Ferry
open Choice (board center distance)
open Recurrent

def startAt (z : Row) (c : Int) (s k : Nat) :=
  (readJob z c 0 s k).source (z (c+74))

def secondAt (z : Row) (c : Int) (s k : Nat) : Option (Config PC) :=
  match readJob z c 5 s k with
  | .pair x y => some (second x y (!z (c+73)))
  | .send _ _ => none

def endAt (z : Row) (c : Int) (s k : Nat) : Option (Config PC) :=
  if z (c-8) || z (c-1) then none
  else some ((Job.send 0 (2*k-s)).finish (z (c+76)))

def payAt (z : Row) (c : Int) (s k : Nat) : Option (Config PC) :=
  match readJob (run z 516) (c-480) 0 s (k+1) with
  | .pair _ _ => none
  | .send r q => some ((Job.send (r+1) (q-1)).due (receiver z c))

def inspect (z : Row) (c : Int) (s k t : Nat) : Option (Config PC) :=
  if t=0 then some (startAt z c s k)
  else if t=5 then secondAt z c s k
  else if t=8 then endAt z c s k
  else if t=524 then payAt z c s k
  else none

def current (z : Row) (b : Nat) :=
  let (m,t) := Choice.Index.read z b
  inspect z (6*m-480*((t/1040:Nat):Int)) (total m) (t/1040) (t%1040)

def checkpoint (j : Job) (g : Bool) (t : Nat) : Option (Config PC) :=
  if t=0 then some (j.source g)
  else if t=5 then
    match j with
    | .pair x y => some (second x y g)
    | .send _ _ => none
  else if t=8 then if j.left=0 then some (j.finish g) else none
  else if t=524 ∧ j.pays=true then some (j.due (j.pick g))
  else none

variable {r z : Row} {j : Job} {n d s k x y t b : Nat} {g f : Bool}

theorem Ready.startAt (a : Ready r n j g d) (v : Valid s k j) :
    Ferry.startAt (board r n d) (center n d) s k=j.source g := by
  have h := a.readJob v 0 (by decide)
  have e := (Choice.positioned r n d 0 74).trans a.launch.2.2.1
  rw [run] at h e
  rw [Ferry.startAt,h,e]

theorem Ready.secondAt (a : Ready r n j g d) (v : Valid s k j) :
    Ferry.secondAt (run (board r n d) 5) (center n d) s k=checkpoint j g 5 := by
  have p := (Choice.positioned r n d 5 73).trans a.checks.2.2.1
  rw [Ferry.secondAt,a.readJob v 5 (by decide)]
  cases j <;> simp [checkpoint,p]

theorem Ready.endAt (a : Ready r n j g d) (v : Valid s k j) :
    Ferry.endAt (run (board r n d) 8) (center n d) s k=checkpoint j g 8 := by
  obtain ⟨_,_,_,u,w,p⟩ := a.checks
  rw [Ferry.endAt,show center n d-8=center n d+(-8) by omega,
    show center n d-1=center n d+(-1) by omega,Choice.positioned,Choice.positioned,
    Choice.positioned,u,w,p]
  cases j with
  | pair x y =>
    cases x <;> cases y <;> simp [checkpoint,Job.left,Job.a,Choice.code,Job.finish,Job.credit]
    simp only [Valid] at v
    rw [show 2*k-s=0 by omega];simp
  | send l q =>
    cases l <;> simp [checkpoint,Job.left,Job.a,Choice.code,Job.finish,Job.credit]
    simp only [Valid] at v
    rw [show 2*k-s=q by omega];simp

theorem Ready.payAt (a : Ready r (n+1) j g d) (v : Valid s k j) (e : Bool) :
    Ferry.payAt (payRow r n d e) (center (n+1) d) s k=
      if j.pays then some (j.due (j.pick g ^^ e)) else none := by
  have u := (a.afterPay e).readJob (v.step (by rw [← a.exactSize];omega)) 0 (by decide)
  rw [run] at u
  rw [Ferry.payAt,resume,show center (n+1) d-480=center n d by unfold center distance;omega,
    u,(a.chosen e).2.2]
  have h := a.exactSize
  cases j with
  | send l q =>
    change n+1=l at h;subst l
    rfl
  | pair x y =>
    change n+1=max x y at h
    cases x <;> cases y <;> first | omega | rfl

theorem Ready.inspect (a : Ready r n j g d) (v : Valid s k j) (t : Nat)
    (l : t≤1040*n+8) :
    Ferry.inspect (run (board r n d) t) (center n d) s k t=checkpoint j g t := by
  by_cases u : t=0
  · rw [u,Ferry.inspect,if_pos rfl,run,a.startAt v];rfl
  by_cases w : t=5
  · rw [w];exact a.secondAt v
  by_cases p : t=8
  · rw [p];exact a.endAt v
  by_cases e : t=524
  · subst t
    cases n with
    | zero => omega
    | succ n =>
      have h := a.payAt v false
      simp only [payRow,if_neg (by decide : ¬false=true),Bool.xor_false] at h
      simpa [Ferry.inspect,checkpoint] using h
  simp [Ferry.inspect,checkpoint,u,w,p,e]

theorem Matches.current (a : Matches x y g (1040*k+t) z)
    (l : t<1040) (ht : 1040*k+t≤1040*max x y+8)
    (hb : Choice.Index.tag (extent x y)+↑(1040*k+t:Nat)≤b) :
    Ferry.current z b=inspect z (center (max x y-k) (padding x y)) (x+y) k t := by
  rw [Ferry.current,a.recover ht hb]
  dsimp only
  rw [total_eq,show (1040*k+t)/1040=k by omega,show (1040*k+t)%1040=t by omega,
    show (6:Int)*↑(extent x y)-480*↑k=center (max x y-k) (padding x y) by
      unfold center extent distance;omega]

/-- All checkpoints, including the terminal stop/sink, and rejection
of all other ticks through this decision. -/
theorem exact (x y : Nat) (g : Bool) {t b : Nat} (ht : t≤1040*max x y+8)
    (hb : Choice.Index.tag (extent x y)+t≤b) :
    current (run (encoding.row (Feedback.input x y g)) t) b=
      checkpoint (job x y (t/1040)) (Choice.pointer x y g (t/1040)) (t%1040) := by
  let k := t/1040
  let u := t%1040
  have eq : t=1040*k+u := by unfold k u;omega
  have p : k≤max x y := by unfold k;omega
  have l : u<1040 := by unfold u;omega
  obtain ⟨v,w⟩ := (compiled x y g).path k p
  have a : Matches x y g (1040*k+u) (run (install x y g) t) := by rw [← eq];exact fun _ _ => rfl
  rw [launch,a.current l (by omega) (by omega)]
  have h : run (install x y g) t=
      run (board (frame (seed x y g) (80*k)) (max x y-k) (padding x y)) u := by
    rw [eq,run_add,install,w]
  rw [h]
  exact v.inspect (valid x y k p) u (by omega)

end Rule30.Two.Ferry
