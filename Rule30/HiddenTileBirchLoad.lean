import Rule30.HiddenTileBirchReports

/-! A common lower inverse gives every active command the same
transition to the next one. The equality west of the handoff
survives even a later comparison edit at a nonnegative site. -/
namespace Rule30.HiddenTile.Birch
open Restart (under pause edge gap Matches Bar Past)
open Ruler (frame)

def stripe : Row := fun i => decide (i%2=0)
def period := 4711+gap 4800

def mouth (y : Row) : Row := fun i =>
  if i<edge 4800 then under (pause 4800) (↑(4800:Nat)-11) (gap 4800) y i
  else stripe i

def plant (a b : Bool) (y : Row) : Row := fun i =>
  if i< -4712 then under pulse (-1) 4711 (mouth y) i
  else Reed.start a b i

def Ready (x : Row) (a b : Bool) (y : Row) := Matches x (plant a b y) 4800

def Safe (v : Nat → Row) (y : Row) :=
  (∀ i,i< -4712 → v 0 i=under pulse (-1) 4711 (mouth y) i) ∧
  (∀ t,t<4711 → Strip (v t) (-4712+↑t) 2 (pulse t)) ∧
  (∀ t,t<4711 → ∀ i,i< -1 → v (t+1) i=step (v t) i)

variable {x y : Row} {a b : Bool} {v : Nat → Row}

theorem Safe.enter (s : Safe v y) : ∀ i,i< -1 → v 4711 i=mouth y i := by
  let out := fun r : Nat => mouth y (-1-↑r-1)
  have h (t d : Nat) (l : t+d=4711) : ∀ i : Nat,
      v t (-4712+↑t-↑i-1)=Restart.rewind pulse t d out i := by
    induction t generalizing d with
    | zero =>
      intro i
      rw [s.1 _ (by omega),under,show d=4711 by omega,
        show ((-1:Int)-↑(4711:Nat)-(-4712+↑(0:Nat)-↑i-1)-1).toNat=i by omega]
    | succ t ih =>
      intro i
      have q : Strip (frame (v t) 0) (-4712+↑t) 2 (pulse t) := by rw [Ruler.origin];exact s.2.1 t (by omega)
      have f := Restart.recover (y:=Restart.rewind pulse (t+1) d out) q
        (fun j => by rw [Ruler.origin];exact ih (d+1) (by omega) j) i
      rw [s.2.2 t (by omega) _ (by omega),
        show (-4712:Int)+↑(t+1)-↑i-1= -4712+↑t-↑i-1+↑(0+1:Nat) by omega]
      exact f
  intro i l
  have u := h 4711 0 rfl (-2-i).toNat
  rw [Restart.rewind] at u
  dsimp only [out] at u
  rwa [show (-4712:Int)+↑(4711:Nat)-↑(-2-i).toNat-1=i by omega,
    show (-1:Int)-↑(-2-i).toNat-1=i by omega] at u

def Released (x y : Row) := ∀ i,i< -1 → x i=mouth y i

theorem Released.bar (g : Released x y) : Bar x 0 (edge 4800) (-2) := by
  intro i l h
  rw [run,g i (by omega),mouth,if_neg (by omega),stripe]

theorem Released.next (g : Released x y) :
    Matches (run x (gap 4800)) y 4800 := by
  have l : ∀ i : Int,i<(↑(4800:Nat):Int)-11-↑(gap 4800) →
      run x 0 i=under (pause 4800) (↑(4800:Nat)-11) (gap 4800) y i := by
    intro i hi
    have a : i<edge 4800 := hi
    rw [run,g i (by unfold edge gap at a;omega),mouth,if_pos a]
  have u := Restart.realized l (fun r hr =>
    ((belt g.bar).clock r (by omega)).trim (by decide) rfl)
  simpa only [Nat.zero_add] using u

theorem Released.quiet (g : Released x y) (w : Warm y) (t : Nat) (l : t<gap 4800) :
    ¬detector.fires (run x t) := by
  have a := g.next
  have e := transition g.bar (by simpa only [Nat.zero_add] using a) w t l
  simpa only [Nat.zero_add] using e

theorem Ready.agree (r : Ready x a b y) (t : Nat) (i : Int)
    (l : -4712+↑t≤i) (u : i+↑t<4789) :
    run x t i=run (Reed.start a b) t i := by
  apply light_cone
  intro j p q
  rw [r _ (by omega),plant,if_neg (by omega)]

theorem Ready.safe (r : Ready x a b y) : Safe (run x) y := by
  refine ⟨?_,?_,fun _ _ _ _ => rfl⟩
  · intro i l
    rw [run,r _ (by omega),plant,if_pos l]
  intro t l i hi
  rw [r.agree _ _ (by omega) (by omega)]
  exact pairAt _ (ordinary a b) t l i hi

theorem Ready.next (r : Ready x a b y) : Matches (run x period) y 4800 := by
  rw [period,run_add]
  exact Released.next r.safe.enter

theorem Ready.reports (r : Ready x a b y) (w : Warm y) (t : Nat) (l : t<period) :
    detector.fires (run x t) ↔ hit a b t := by
  by_cases e : t<4711
  · rw [congruent (fun i p q => r.agree t i (by omega) (by omega)),single,hit]
    exact (and_iff_right e).symm
  rw [show t=4711+(t-4711) by omega,run_add]
  exact iff_of_false (Released.quiet r.safe.enter w _ (by unfold period at l;omega))
    (by rintro ⟨g,_⟩;omega)

end Rule30.HiddenTile.Birch
