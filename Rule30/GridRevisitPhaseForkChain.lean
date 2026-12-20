import Rule30.GridRevisitPhaseForkFetch

/-!
The same live cell chooses whether to fetch and charges 34 ticks
when the arm is sent. The next instruction receives the resulting
state with the full clock prefix preserved.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Fork.Fetch
open HiddenFollow.Phase HiddenTile
open Bridge (Arrival)
open Ruler (frame)
open Relay (put)

def Job.finish (e : Job) (j : Int) := j-1194-↑e.size
def Chain (x : Row) (j : Int) (p : Nat) : List Job → Prop
  | [] => True
  | e::v => Cold x j p [true] ∧ Stock x (j-1194) (p+13) e.tiles ∧
      Chain x (e.finish j) (p+13) v

def Ready (x : Row) (j : Int) (d : Bool) (e : Job) (v : List Job) :=
  Tap.Core x j d ∧ Stock x j 531 e.tiles ∧ Chain x (j-↑e.size) 531 v

def Signal (x : Row) (j : Int) (p t : Nat) (d : Bool) :=
  Arrival x j p (out d) (t+lag d)

variable {x y : Row} {j : Int} {p q t : Nat} {d : Bool} {e : Job} {v : List Job}

theorem Signal.rephase (h : Signal x j p t d) (l : p%34=q%34) :
    Signal x j q t d :=
  ⟨fun i m => (h.1 i m).rephase (by omega),h.2.1,by rw [←h.2.2];omega⟩

theorem Idle.rephase (h : Idle x j p t) (l : p%34=q%34) : Idle x j q t :=
  fun i m => (h i m).rephase (by omega)

theorem Chain.congr (h : Chain x j p v) (l : ∀ i<j,x i=y i) : Chain y j p v := by
  induction v generalizing j p with
  | nil => trivial
  | cons e v ih =>
    rw [Chain] at h ⊢
    exact ⟨h.1.congr l,h.2.1.congr (fun i m => l _ (by omega)),
      ih h.2.2 (fun i m => l _ (by unfold Job.finish at m;omega))⟩

theorem Chain.rephase (h : Chain x j p v) (l : p%34=q%34) : Chain x j q v := by
  induction v generalizing j p q with
  | nil => trivial
  | cons e v ih =>
    rw [Chain] at h ⊢
    exact ⟨h.1.rephase l,h.2.1.rephase (by omega),ih h.2.2 (by omega)⟩

theorem Stock.after (h : Stock x j p e.tiles) (a : Idle x j p t) :
    Stock (frame x t) j (p+t) e.tiles ∧ Idle x (j-↑e.size) p t := by
  obtain ⟨u,z⟩ := h.wait a
  rw [e.bounds.1,e.bounds.2] at z
  exact ⟨u,z.rephase (by omega)⟩

theorem previous (h : Cold x j p [true]) (a : Idle x j p t) :
    Idle x (j-1194) (p+13) t := by
  intro i l
  have z := h.wait (t:=i) (fun k r => a k (by omega))
  rw [Cold] at z
  rw [show p+13+i=p+i+13 by omega]
  exact exposed z.1

theorem Chain.wait (h : Chain x j p v) (a : Idle x j p t) :
    Chain (frame x t) j (p+t) v := by
  induction v generalizing j p with
  | nil => trivial
  | cons e v ih =>
    rw [Chain] at h ⊢
    have z := Stock.after (e:=e) h.2.1 (previous h.1 a)
    rw [show p+t+13=p+13+t by omega]
    exact ⟨h.1.wait a,z.1,ih h.2.2 z.2⟩

theorem Ready.write (h : Ready x j d e v) (b : Bool) :
    Ready (put x (j+519) b) j b e v := by
  refine ⟨h.1.write b,h.2.1.congr ?_,h.2.2.congr ?_⟩ <;>
    intro i l <;> rw [put,if_neg (by omega)]

theorem after_tap (h : Tap.Core x j d) :
    Arrival x j 531 (Tap.out d) (Tap.delay d) :=
  ⟨h.exit.2,h.exit.1,by cases d <;> decide⟩

theorem guide (h : Arrival x j p (Tap.out d) (t+Tap.delay d))
    (r : Stock x j p e.tiles) :
    Signal x (j-↑e.size) p (t+(e.cost d-500)) (e.eval d) := by
  have z := Fork.travel Fork.verified h r
  rw [e.bounds.1,e.bounds.2,(e.answer d).1,Nat.add_assoc,(e.answer d).2,←Nat.add_assoc] at z
  exact Signal.rephase z (by omega)

theorem Ready.send (h : Ready x j d e v) :
    Signal x (j-↑e.size) 531 (e.cost d-500) (e.eval d) := by
  have z := after_tap h.1
  have u := guide (t:=0) (e:=e) (by rw [Nat.zero_add];exact z) h.2.1
  rwa [Nat.zero_add] at u

theorem sample (a : Signal x j p t d) (h : Cold x j p [true]) :
    Tap.Core (frame x (t+500)) (j-1194) d ∧
    Arrival x (j-1194) (p+13) (Tap.out d) (t+500+Tap.delay d) := by
  have f := (h.wait a.1).rephase a.2.2
  rw [Cold] at f
  have z := Tap.enter a.2.1 f.1
  have y := Bridge.Arrival.go a h
  rw [show Tap.value (out d)=d by cases d <;> decide,←Ruler.add,
    show t+lag d+(Tap.start (out d)+1)=t+500 by cases d <;> simp [lag,out,Tap.start,State.phase]] at z
  rw [show finish (out d) [true]=Tap.out d by cases d <;> decide,
    show t+lag d+elapsed (out d) [true]=t+500+Tap.delay d by
      rw [Nat.add_assoc,Nat.add_assoc];congr 1;cases d <;> decide] at y
  exact ⟨z,y⟩

theorem Chain.enter (h : Chain x j p (e::v)) (a : Signal x j p t d) :
    Ready (frame x (t+500)) (j-1194) d e v := by
  rw [Chain] at h
  obtain ⟨u,z⟩ := sample a h.1
  have c : (p+13+(t+500))%34=531%34 := by
    have f : (lag d+18)%34=(out d).phase%34 := by cases d <;> decide
    have g := a.2.2
    omega
  have w := Stock.after (e:=e) (t:=t+500) h.2.1 (fun i l => z.1 i (by omega))
  exact ⟨u,w.1.rephase c,(h.2.2.wait w.2).rephase c⟩

theorem Chain.step (h : Chain x j p (e::v)) (a : Signal x j p t d) :
    Signal x (e.finish j) (p+13) (t+e.cost d) (e.eval d) := by
  rw [Chain] at h
  have z := guide (e:=e) (sample a h.1).2 h.2.1
  have g : 500≤e.cost d := by unfold Job.cost;omega
  rwa [show t+500+(e.cost d-500)=t+e.cost d by omega] at z

end Rule30.Grid.Revisit.PhaseCounter.Fork.Fetch
