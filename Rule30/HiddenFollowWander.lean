import Rule30.HiddenFollowTallyControl

/-!
Variable-speed register motion. Each instruction starts at a live
sample and ends at another. A bare step uses the read mechanism once,
while an ordinary unary step first applies the given operation. A
bare step followed by an inversion preserves the live value and
changes the distance travelled per tick according to that value.
-/
namespace Rule30.HiddenFollow.Phase.Wander
open Tally (Placed Section mark)
open Unary (Op)
open Bridge (Arrival)
open Ruler (frame)
open HiddenTile.Fir (view)
open HiddenTile.Relay (put)

inductive Cmd
  | bare
  | op (a : Op)
  deriving DecidableEq

def Cmd.extra : Cmd → List Section
  | .bare => []
  | .op a => [.panel a]

def Cmd.space : Cmd → Nat
  | .bare => 1194
  | .op _ => 4983

def Cmd.phase : Cmd → Nat
  | .bare => 13
  | .op _ => 32

def Cmd.ticks : Cmd → Bool → Nat
  | .bare,d => if d then 871 else 905
  | .op _,_ => 3742

def Cmd.apply : Cmd → Bool → Bool
  | .bare,d => !d
  | .op a,d => a.apply d

def code : List Cmd → List Section
  | [] => []
  | a::v => .sample::(a.extra ++ code v)

def remain : List Cmd → List Section
  | [] => []
  | a::v => a.extra ++ (.sample::remain v)

def space : List Cmd → Nat
  | [] => 0
  | a::v => a.space+space v

def shift : List Cmd → Nat
  | [] => 0
  | a::v => a.phase+shift v

def time (d : Bool) : List Cmd → Nat
  | [] => 0
  | a::v => a.ticks d + time (a.apply d) v

def value (d : Bool) : List Cmd → Bool
  | [] => d
  | a::v => value (a.apply d) v

def Live (x : Row) (j : Int) (d : Bool) (v : List Cmd) :=
  Tap.Core x j d ∧ Placed x j 531 (remain v)

theorem algebra (d : Bool) (u v : List Cmd) :
    space (u++v)=space u+space v ∧ shift (u++v)=shift u+shift v ∧
    value d (u++v)=value (value d u) v ∧ time d (u++v)=time d u+time (value d u) v ∧
    code (u++v)=code u++code v ∧ remain (u++v)=remain u++remain v := by
  induction u generalizing d with
  | nil => simp [space,shift,value,time,code,remain]
  | cons a u ih =>
    obtain ⟨w,s,v,t,c,r⟩ := ih (a.apply d)
    simp only [List.cons_append,space,shift,value,time,code,remain,w,s,v,t,c,r,
      Nat.add_assoc,List.append_assoc,true_and]

theorem rotate (v : List Cmd) : code v++[.sample]=.sample::remain v := by
  induction v with
  | nil => rfl
  | cons a v ih => rw [code,remain,List.cons_append,List.append_assoc,ih]

variable {x y : Row} {j k : Int} {s : State} {d : Bool} {p t : Nat} {v : List Cmd} {a : Cmd}

theorem enter (h : Placed x j p (code v++[.sample])) (r : Arrival x j p s t) :
    Live (frame x (t+mark s)) (j-1194) (Tap.value s) v := by
  rw [rotate,Placed] at h
  have f := (h.1.wait r.1).rephase r.2.2
  have e := Tap.enter r.2.1 f
  have b := Section.pass h.1 r rfl
  rw [←Ruler.add] at e
  refine ⟨e,h.2.wait ?_ ?_⟩
  · intro i l
    have w : mark s≤Section.sample.cost s := by cases s <;> decide
    exact b.1 i (by omega)
  change (p+13+(t+mark s))%34=531%34
  have w : s.phase+mark s=518 := by cases s <;> decide
  have z := r.2.2
  omega

theorem advance (a : Cmd) (d : Bool) :
    Tally.width a.extra+1194=a.space ∧
    Tally.legal (Tap.out d) a.extra=true ∧
    Tap.value (Tally.finish (Tap.out d) a.extra)=a.apply d ∧
    Tap.delay d+Tally.duration (Tap.out d) a.extra+mark (Tally.finish (Tap.out d) a.extra)=a.ticks d := by
  cases a with
  | bare => cases d <;> decide
  | op q => cases q <;> cases d <;> decide

theorem Live.next (h : Live x j d (a::v)) :
    Live (frame x (a.ticks d)) (j-↑a.space) (a.apply d) v := by
  obtain ⟨z,e⟩ := h.1.exit
  have r : Arrival x j 531 (Tap.out d) (Tap.delay d) := ⟨e,z,by cases d <;> decide⟩
  have q := h.2
  rw [remain,←rotate] at q
  obtain ⟨w,l,b,t⟩ := advance a d
  obtain ⟨u,c⟩ := q.travel r l
  have g := enter c u
  rwa [b,t,show j-↑(Tally.width a.extra)-1194=j-↑a.space by omega] at g

theorem Live.go {u : List Cmd} (h : Live x j d (u++v)) :
    Live (frame x (time d u)) (j-↑(space u)) (value d u) v := by
  induction u generalizing j x d with
  | nil => simpa [time,value,space,Ruler.origin] using h
  | cons a u ih =>
    rw [List.cons_append] at h
    have g := ih h.next
    rw [←Ruler.add] at g
    rw [time,value,space,show j-↑(a.space+space u)=j-↑a.space-↑(space u) by omega]
    exact g

theorem Live.write (h : Live x j d v) (b : Bool) : Live (put x (j+519) b) j b v := by
  refine ⟨h.1.write b,h.2.congr ?_⟩
  intro i l
  rw [put,if_neg (by omega)]

theorem move {w : List Section} (h : Placed x j p w) (e : ∀ i, x i=y (i+k)) :
    Placed y (j+k) p w := by
  induction w generalizing j p with
  | nil => trivial
  | cons a w ih =>
    rw [Placed] at h ⊢
    rw [show j+k-↑a.size=j-↑a.size+k by omega]
    refine ⟨fun i l => ?_,ih h.2⟩
    rw [show j+k-↑a.size+↑i=j-↑a.size+↑i+k by omega,←e]
    exact h.1 i l

theorem Live.physical (h : Live (frame x t) j d v) :
    Live (run x t) (j+↑t) d v := by
  have e : view (frame x t) j=view (run x t) (j+↑t) := by
    funext i
    rw [view,frame,view,show j+↑t+i=j+i+↑t by omega]
  refine ⟨?_,move h.2 (fun _ => rfl)⟩
  obtain ⟨z,g⟩ := h.1
  rw [e] at g
  exact ⟨z,g⟩

end Rule30.HiddenFollow.Phase.Wander
