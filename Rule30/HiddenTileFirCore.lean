import Rule30.HiddenTileAlderQueue

/-! An independently chosen western continuation receives the generated
head. All cells strictly west of the delivered bit agree with that
continuation. The launch, writer veto and child veto use one clock. -/
namespace Rule30.HiddenTile.Fir
open Restart (under)
open Ruler (frame)

def view (x : Row) (h : Int) : Row := fun i => x (h+i)

theorem view_step (x : Row) (h : Int) : step (view x h)=view (step x) h := by
  funext i
  rw [step,view,view,view,view,step,show h+(i-1)=h+i-1 by omega,Int.add_assoc]

theorem view_run (x : Row) (h : Int) (t : Nat) : run (view x h) t=view (run x t) h := by
  induction t with
  | zero => rfl
  | succ t ih => rw [run,ih,view_step,run]

theorem view_under (y : Row) (h : Int) (c : Nat → Nat) (j : Int) (t : Nat) :
    under c j t (view y h)=view (under c (h+j) t y) h := by
  funext i
  rw [under,view,under,show h+j-↑t-(h+i)-1=j-↑t-i-1 by omega]
  simp only [view,show ∀r : Nat,h+(j-↑r-1)=h+j-↑r-1 by intros;omega]

def clock (t : Nat) := if t<4849 then Alder.pulse t else 3
def tail (h : Int) (y : Row) : Row := fun i =>
  if i<h-1 then under (fun _ => 1) (h+1) 2 y i else true

def source (a b : Bool) (y : Row) : Row := fun i =>
  if i< -4850 then under clock 0 4850 (tail 0 y) i else Reed.start a b i

def Ready (x : Row) (a b : Bool) (y : Row) :=
  ∀ i,i<4989 → x i=source a b y i

def Pulse (v : Nat → Row) (y : Row) :=
  (∀ i,i< -4850 → v 0 i=under clock 0 4850 (tail 0 y) i) ∧
  (∀ t,t<4850 → Strip (v t) (-4850+↑t) 2 (clock t)) ∧
  (∀ t,t<4850 → ∀ i,i<0 → v (t+1) i=step (v t) i)

def Output (x : Row) (b : Bool) (y : Row) := x 1=b ∧ ∀ i,i<1 → x i=y i

variable {x y : Row} {a b : Bool} {v : Nat → Row}

theorem Pulse.enter (s : Pulse v y) : ∀ i,i<0 → v 4850 i=tail 0 y i := by
  let out := fun r : Nat => tail 0 y (0-↑r-1)
  have h (t u : Nat) (l : t+u=4850) : ∀ i : Nat,
      v t (-4850+↑t-↑i-1)=Restart.rewind clock t u out i := by
    induction t generalizing u with
    | zero =>
      intro i
      rw [s.1 _ (by omega),under,show u=4850 by omega,
        show ((0:Int)-↑(4850:Nat)-(-4850+↑(0:Nat)-↑i-1)-1).toNat=i by omega]
    | succ t ih =>
      intro i
      have q : Strip (frame (v t) 0) (-4850+↑t) 2 (clock t) := by
        rw [Ruler.origin];exact s.2.1 t (by omega)
      have f := Restart.recover (y:=Restart.rewind clock (t+1) u out) q
        (fun j => by rw [Ruler.origin];exact ih (u+1) (by omega) j) i
      rw [s.2.2 t (by omega) _ (by omega),
        show (-4850:Int)+↑(t+1)-↑i-1= -4850+↑t-↑i-1+↑(0+1:Nat) by omega]
      exact f
  intro i l
  have u := h 4850 0 rfl (-1-i).toNat
  rw [Restart.rewind] at u
  dsimp only [out] at u
  rwa [show (-4850:Int)+↑(4850:Nat)-↑(-1-i).toNat-1=i by omega,
    show (0:Int)-↑(-1-i).toNat-1=i by omega] at u

theorem deliver (l : ∀i<0,x i=tail 0 y i)
    (r : Strip x 0 4 (8*(!b).toNat)) : Output (run x 2) b y := by
  have f : Strip x (-1) 5 (16*(!b).toNat+1) := by
    have g : Strip x (-1) 1 1 := by
      intro i hi
      rw [show i=0 by omega,l _ (by decide)]
      rfl
    rw [show 16*(!b).toNat+1=2^1*(8*(!b).toNat)+1 by omega]
    exact Pace.join (j:=0) g r (by decide)
  have m : Strip (frame x 1) (-1) 3 (Pace.roll (16*(!b).toNat+1) 1) :=
    Strip.next (t:=0) (by rw [Ruler.origin];exact f)
  have u := m.next
  constructor
  · exact (u 0 (by decide)).trans (by cases b <;> decide +kernel)
  apply Restart.realized (t:=0) (d:=2) (c:=fun _ => 1)
  · intro i hi
    rw [run,l i (by omega),tail,if_pos (by omega),Int.zero_add]
  intro t ht
  rcases show t=0 ∨ t=1 by omega with rfl|rfl
  · rw [Ruler.origin]
    exact f.trim (by decide) (by cases b <;> decide)
  exact m.trim (by decide) (by cases b <;> decide +kernel)

theorem Ready.agree (r : Ready x a b y) (t : Nat) (i : Int)
    (l : -4850+↑t≤i) (u : i+↑t<4989) :
    run x t i=run (Reed.start a b) t i := by
  apply light_cone
  intro j p q
  rw [r _ (by omega),source,if_neg (by omega)]

end Rule30.HiddenTile.Fir
