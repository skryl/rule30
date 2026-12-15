import Rule30.HiddenTileAlderEarly

/-! A common lower inverse gives every active command the same
transition to the next one. The equality west of the handoff
survives even a later comparison edit at a nonnegative site. -/
namespace Rule30.HiddenTile.Alder
open Restart (under pause edge gap Matches Bar Past)
open Ruler (frame)

open Birch (stripe pair field Common)

def pulse (t : Nat) := pair (field t (4849-t)) (field t (4848-t))
def period := 4849+gap 5000

def mouth (d : Bool) (y : Row) : Row := fun i =>
  if i<edge 5000 then under (pause 5000) (↑(5000:Nat)-11) (gap 5000) y i
  else if i< -5 then stripe i else if i= -2 then d else decide (i%2=1)

def plant (a b d : Bool) (y : Row) : Row := fun i =>
  if i< -4850 then under pulse (-1) 4849 (mouth d y) i
  else Reed.start a b i

def Ready (x : Row) (a b d : Bool) (y : Row) := Matches x (plant a b d y) 5000

def Safe (v : Nat → Row) (d : Bool) (y : Row) :=
  (∀ i,i< -4850 → v 0 i=under pulse (-1) 4849 (mouth d y) i) ∧
  (∀ t,t<4849 → Strip (v t) (-4850+↑t) 2 (pulse t)) ∧
  (∀ t,t<4849 → ∀ i,i< -1 → v (t+1) i=step (v t) i)

variable {x y : Row} {a b d : Bool} {v : Nat → Row}

theorem Safe.enter (s : Safe v d y) : ∀ i,i< -1 → v 4849 i=mouth d y i := by
  let out := fun r : Nat => mouth d y (-1-↑r-1)
  have h (t u : Nat) (l : t+u=4849) : ∀ i : Nat,
      v t (-4850+↑t-↑i-1)=Restart.rewind pulse t u out i := by
    induction t generalizing u with
    | zero =>
      intro i
      rw [s.1 _ (by omega),under,show u=4849 by omega,
        show ((-1:Int)-↑(4849:Nat)-(-4850+↑(0:Nat)-↑i-1)-1).toNat=i by omega]
    | succ t ih =>
      intro i
      have q : Strip (frame (v t) 0) (-4850+↑t) 2 (pulse t) := by rw [Ruler.origin];exact s.2.1 t (by omega)
      have f := Restart.recover (y:=Restart.rewind pulse (t+1) u out) q
        (fun j => by rw [Ruler.origin];exact ih (u+1) (by omega) j) i
      rw [s.2.2 t (by omega) _ (by omega),
        show (-4850:Int)+↑(t+1)-↑i-1= -4850+↑t-↑i-1+↑(0+1:Nat) by omega]
      exact f
  intro i l
  have u := h 4849 0 rfl (-2-i).toNat
  rw [Restart.rewind] at u
  dsimp only [out] at u
  rwa [show (-4850:Int)+↑(4849:Nat)-↑(-2-i).toNat-1=i by omega,
    show (-1:Int)-↑(-2-i).toNat-1=i by omega] at u


def Released (x : Row) (d : Bool) (y : Row) := ∀ i,i< -1 → x i=mouth d y i

theorem Released.bar (g : Released x d y) : Bar x 0 (edge 5000) (-6) := by
  intro i l h
  rw [run,g i (by omega),mouth,if_neg (by omega),if_pos (by omega),stripe]

theorem Released.next (g : Released x d y) :
    Matches (run x (gap 5000)) y 5000 := by
  have l : ∀ i : Int,i<(↑(5000:Nat):Int)-11-↑(gap 5000) →
      run x 0 i=under (pause 5000) (↑(5000:Nat)-11) (gap 5000) y i := by
    intro i hi
    have a : i<edge 5000 := hi
    rw [run,g i (by unfold edge gap at a;omega),mouth,if_pos a]
  have u := Restart.realized l (fun r hr =>
    ((belt g.bar).clock r (by omega)).trim (by decide) rfl)
  simpa only [Nat.zero_add] using u

theorem Released.quiet (g : Released x d y) (w : Warm y) (t : Nat)
    (lo : 9≤t) (l : t<gap 5000) :
    ¬detector.fires (run x t) := by
  have a := g.next
  have e := transition g.bar (by simpa only [Nat.zero_add] using a) w t lo l
  simpa only [Nat.zero_add] using e

theorem Released.gate (g : Released x d y) (z : Strip x (-1) 9 (2*(Mast.fixed b 8%256)+1)) :
    Gate x b d := by
  have e : Strip x (-5) 4 (5+8*d.toNat) := by
    intro i l
    rw [g _ (by omega),mouth,if_neg (by unfold edge gap;omega),if_neg (by omega)]
    exact (show ∀ d : Bool,∀ i : Fin 4,
      (if (-5:Int)+↑i.val= -2 then d else decide ((-5+↑i.val:Int)%2=1))=
        (5+8*d.toNat).testBit i.val by decide) d ⟨i,l⟩
  have h := Pace.join (j:= -1) (l:=4) (u:=5+8*d.toNat) e z (by cases d <;> decide)
  have a : 2^4*(2*(Mast.fixed b 8%256)+1)+(5+8*d.toNat)=panel b d :=
    by unfold panel;omega
  rw [a] at h
  exact ⟨g.bar,h⟩

theorem Released.swap (g : Released x d y) : Released (Mast.flip x (-2)) (!d) y := by
  intro i l
  rw [Mast.flip,g i l,mouth,mouth]
  by_cases p : i= -2
  · subst i
    simp only [if_true,if_pos rfl,if_neg (by unfold edge gap;omega : ¬(-2:Int)<edge 5000),
      if_neg (by decide : ¬(-2:Int)< -5)]
  rw [if_neg p,if_neg p,if_neg p]

theorem Ready.agree (r : Ready x a b d y) (t : Nat) (i : Int)
    (l : -4850+↑t≤i) (u : i+↑t<4989) :
    run x t i=run (Reed.start a b) t i := by
  apply light_cone
  intro j p q
  rw [r _ (by omega),plant,if_neg (by omega)]

theorem Ready.editAgree (r : Ready x a b d y) (k j t : Nat) (i : Int)
    (l : -4850+↑t≤i) (u : i+↑t<4989) :
    Reed.history x k j t i=Reed.history (Reed.start a b) k j t i := by
  apply Birch.editCone
  intro m p q
  rw [r _ (by omega),plant,if_neg (by omega)]

end Rule30.HiddenTile.Alder
