import Rule30.DoubleRelayScaleGate

/-!
Single-row readout for the shared test and both arithmetic paths.
Only the timing marker and the current counter tracks are needed.
The two cells that decode the incoming branch direction are separate
from the X-zero wire.
-/
namespace Rule30.Two.RelayScale
open Choice (board center distance)
open Ferry (payRow receiver readJob Valid Matches)
open Recurrent

def onSecond (a : Task) (g : Bool) : Option (Config PC) :=
  match a with
  | .pair x y => some (second x y g)
  | .send 0 q => if g then some (Two.step program (branch q true)) else none
  | _ => none

def onBranch (a : Task) (g : Bool) : Option (Config PC) :=
  match a with
  | .send 0 q => some (branch q g)
  | _ => none

def onPay (a : Task) (g : Bool) : Option (Config PC) :=
  if a.pays then some (a.pending g) else none

def onAgain (a : Task) (g : Bool) : Option (Config PC) :=
  if (a.pending g).pc=.twice then some (Two.step program (a.pending g)) else none

def checkpoint (a : Task) (g : Bool) (t : Nat) : Option (Config PC) :=
  if t=0 then some (a.source g)
  else if t=4 then onBranch a g
  else if t=5 then onSecond a g
  else if t=8 then if a.raw.left=0 then some (a.finish g) else none
  else if t=524 then onPay a.next (a.raw.pick g)
  else if t=525 then onAgain a.next (a.raw.pick g)
  else none

def future (z : Row) (c : Int) (s k t : Nat) :=
  Task.decode (readJob (run z (1040-t)) (c-480) 0 s (k+1))

def before (a : Task) (g : Bool) : Option (Config PC) :=
  match a with
  | .scale q 0 => some (branch q g)
  | _ => none

def inspect (z : Row) (c : Int) (s k t : Nat) : Option (Config PC) :=
  if t=0 then some ((Task.decode (readJob z c 0 s k)).source (z (c+74)))
  else if t=4 then if z (c-12) then none else before (future z c s k 4) (z (c+74))
  else if t=5 then onSecond (Task.decode (readJob z c 5 s k)) (!z (c+73))
  else if t=8 then
    if z (c-8) || z (c-1) then none
    else if z (c+76) then some ⟨.sink,2*k-s,0⟩ else some ⟨.stop,0,(2*k-s)/2⟩
  else if t=524 then onPay (future z c s k 524) (receiver z c)
  else if t=525 then onAgain (future z c s k 525) (later z c)
  else none

def current (z : Row) (b : Nat) :=
  let (m,t) := Choice.Index.read z b
  inspect z (6*m-480*((t/1040:Nat):Int)) (Ferry.total m) (t/1040) (t%1040)

variable {r z : Row} {j : Task} {n d s k x y t b : Nat} {g : Bool}

private theorem advance {u : Bool} (a : Ready r (n+1) j g d) (v : Valid s k j.raw)
    (h : Ferry.Ready z n j.raw.next u d) :
    Task.decode (readJob (board z n d) (center n d) 0 s (k+1))=j.next := by
  have p := h.readJob (v.step (by rw [← a.exactSize];omega)) 0 (by decide)
  rw [run] at p
  rw [p,j.lower (by rw [← a.exactSize];omega),Task.recover]

theorem look (a : Ready r (n+1) j g d) (v : Valid s k j.raw) (t : Nat) (l : t≤1040) :
    future (run (board r (n+1) d) t) (center (n+1) d) s k t=j.next := by
  rw [future,← run_add,show t+(1040-t)=1040 by omega,Choice.turn,
    show center (n+1) d-480=center n d by unfold center distance;omega]
  exact advance a v a.next

theorem payRead (a : Ready r (n+1) j g d) (v : Valid s k j.raw) (f : Bool) :
    inspect (payRow r n d f) (center (n+1) d) s k 524=onPay j.next (j.raw.pick g ^^ f) ∧
    inspect (run (payRow r n d f) 1) (center (n+1) d) s k 525=onAgain j.next (j.raw.pick g ^^ f) := by
  have u := advance a v (a.afterPay f)
  have p : future (payRow r n d f) (center (n+1) d) s k 524=j.next := by
    rw [future,show 1040-524=516 by decide,Ferry.resume,
      show center (n+1) d-480=center n d by unfold center distance;omega,u]
  have w : future (run (payRow r n d f) 1) (center (n+1) d) s k 525=j.next := by
    rw [future,← run_add,show 1+(1040-525)=516 by decide,Ferry.resume,
      show center (n+1) d-480=center n d by unfold center distance;omega,u]
  simp [inspect,p,w,(a.chosen f).2.2,later_eq a f]

private theorem at4 (a : Ready r n j g d) (v : Valid s k j.raw) :
    inspect (run (board r n d) 4) (center n d) s k 4=onBranch j g := by
  obtain ⟨u,p,_⟩ := taps a
  simp only [inspect,show (4:Nat)≠0 by decide,if_false,if_true,u,p]
  cases n with
  | zero =>
    have h := a.exactSize
    cases j with
    | pair x y =>
      change 0=max (up x y) (up y x) at h
      unfold up at h
      obtain ⟨rfl,rfl⟩ : x=0 ∧ y=0 := by omega
      rfl
    | send => contradiction
    | scale r u =>
      change 0=r at h;subst r;rfl
  | succ n =>
    rw [look a v _ (by decide)]
    cases j with
    | pair x y => cases x <;> cases y <;> simp [Task.next,before,onBranch]
    | send r q => cases r <;> rfl
    | scale => simp [Task.next,before,onBranch]

private theorem endedAt (a : Ready r n j g d) (v : Valid s k j.raw) :
    inspect (run (board r n d) 8) (center n d) s k 8=checkpoint j g 8 := by
  obtain ⟨_,_,_,u,w,p⟩ := a.checks
  simp only [inspect,checkpoint,show (8:Nat)≠0 by decide,show (8:Nat)≠4 by decide,
    show (8:Nat)≠5 by decide,if_false,if_true]
  rw [show center n d-8=center n d+(-8) by omega,
    show center n d-1=center n d+(-1) by omega,Choice.positioned,Choice.positioned,
    Choice.positioned,u,w,p,Task.finish]
  generalize e : j.raw=z at v ⊢
  cases z with
  | pair x y =>
    cases x <;> cases y <;> simp [Ferry.Job.left,Ferry.Job.a,Choice.code,Ferry.Job.credit]
    simp only [Valid] at v
    rw [show 2*k-s=0 by omega]
    cases g <;> rfl
  | send l q =>
    cases l <;> simp [Ferry.Job.left,Ferry.Job.a,Choice.code,Ferry.Job.credit]
    simp only [Valid] at v
    rw [show 2*k-s=q by omega]
    cases g <;> rfl

theorem located (a : Ready r n j g d) (v : Valid s k j.raw) (t : Nat) (l : t≤1040*n+8) :
    inspect (run (board r n d) t) (center n d) s k t=checkpoint j g t := by
  by_cases u : t=0
  · subst t
    have p := (Choice.positioned r n d 0 74).trans a.launch.2.2.1
    simp only [inspect,checkpoint,if_true,p,a.readJob v 0 (by decide),Task.recover]
  by_cases w : t=4
  · subst t;exact at4 a v
  by_cases m : t=5
  · subst t
    have p := (Choice.positioned r n d 5 73).trans a.checks.2.2.1
    simp [inspect,checkpoint,p,a.readJob v 5 (by decide),Task.recover]
  by_cases p : t=8
  · subst t;exact endedAt a v
  by_cases e : t=524 ∨ t=525
  · cases n with
    | zero => omega
    | succ n =>
      obtain ⟨ll,rr⟩ := payRead a v false
      simp only [payRow,if_neg (by decide : ¬false=true),Bool.xor_false,← run_add] at ll rr
      rcases e with eq|eq <;> subst t
      · exact ll
      exact rr
  simp [inspect,checkpoint,u,w,m,p,show t≠524 by omega,show t≠525 by omega]

theorem observed (a : Matches (up x y) (up y x) g (1040*k+t) z)
    (l : t<1040) (ht : 1040*k+t≤1040*slots x y+8)
    (hb : Choice.Index.tag (extent x y)+↑(1040*k+t:Nat)≤b) :
    current z b=inspect z (center (slots x y-k) (padding x y)) (up x y+up y x) k t := by
  rw [current,a.recover ht hb]
  dsimp only
  rw [Ferry.total_eq,show (1040*k+t)/1040=k by omega,show (1040*k+t)%1040=t by omega]
  change inspect z (6*↑(extent x y)-480*↑k) _ _ _=_
  rw [show (6:Int)*↑(extent x y)-480*↑k=center (slots x y-k) (padding x y) by
      change (6:Int)*↑(distance (slots x y) (padding x y))-480*↑k=_
      unfold center distance;omega]

theorem exact (x y : Nat) (g : Bool) {t b : Nat} (ht : t≤1040*slots x y+8)
    (hb : Choice.Index.tag (extent x y)+t≤b) :
    current (run (encoding.row (Feedback.input x y g)) t) b=
      checkpoint (phase x y (t/1040)) (Choice.pointer x y g (t/1040)) (t%1040) := by
  let k := t/1040
  let u := t%1040
  have eq : t=1040*k+u := by unfold k u;omega
  have p : k≤slots x y := by unfold k;omega
  have l : u<1040 := by unfold u;omega
  obtain ⟨v,w⟩ := (Ferry.compiled (up x y) (up y x) g).path k p
  have a : Matches (up x y) (up y x) g (1040*k+u) (run (install x y g) t) := by
    rw [← eq];exact fun _ _ => rfl
  rw [launch,observed a l (by omega) (by omega)]
  have h : run (install x y g) t=
      run (board (frame (Ferry.seed (up x y) (up y x) g) (80*k)) (slots x y-k) (padding x y)) u := by
    rw [eq,run_add,install,Ferry.install,w];rfl
  rw [h]
  have b0 := Ferry.valid (up x y) (up y x) k p
  rw [physical _ _ _ p,direction] at v
  rw [physical _ _ _ p] at b0
  exact located v b0 u (by change u≤1040*(slots x y-k)+8;omega)

end Rule30.Two.RelayScale
