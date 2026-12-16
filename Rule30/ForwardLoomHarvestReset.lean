import Rule30.ForwardLoomHarvestAlign

/-! Every survivor, including each separate intervention, returns
to the same ordinary class on the fixed live western supply. -/
namespace Rule30.ForwardLoom.Harvest
open Seam Cycle
open Watched.Control (Rail build)

def lane (w : Word) (x : Nat) := Recall.line w Live.supply x

def Returns (X : Row) (n : Nat) :=
  ∃y,low (home false) y ∧ Route X n (Live.state y)

theorem prepend {X Y : Row} {n m : Nat} (g : Route X n Y) (h : Returns Y m) :
    Returns X (n+m) := by
  obtain ⟨y,r,t⟩ := h
  exact ⟨_,r,g.join t⟩

theorem reset (x : Nat) :
    low Harvest.clear (Watched.Control.high 70 x) := by
  rw [show 70=16+54 by decide,Watched.Control.high_add]
  generalize Watched.Control.high 16 x=y
  have e := Watched.Control.clean y
  have g : ∀i : Fin 8,2730+4096*i.val∈Harvest.clear := by decide +kernel
  rw [low,show Watched.Control.high 54 y%32768=
      2730+4096*((Watched.Control.high 54 y/4096)%8) by omega]
  exact g ⟨_,by omega⟩

theorem holdHigh (k : Nat) : Rhythm (List.replicate (2*k) true) := by
  induction k with
  | zero => exact .ender
  | succ k ih =>
    rw [Nat.mul_succ,List.replicate_succ,List.replicate_succ]
    exact .pair true ih

theorem cleanHigh (n x : Nat) :
    Recall.Clean (List.replicate n true) x ∧
    Watched.Control.Store.feed (List.replicate n true) x=Watched.Control.high n x := by
  induction n generalizing x with
  | zero => exact ⟨True.intro,rfl⟩
  | succ n ih =>
    rw [List.replicate_succ,Watched.Control.Store.feed,Watched.Control.high]
    exact ⟨⟨by simp,(ih _).1⟩,(ih _).2⟩

theorem route {w : Word} {x n : Nat} (h : Recall.Clean w x) (g : Rhythm w)
    (e : w.length=2*n) (u : Rail) :
    Route (Recall.line w u x) n (build u (Watched.Control.Store.feed w x)) := by
  have r := h.done u
  rw [e] at r
  exact ⟨r,r.eq,fun j l => Recall.beat g h u j (by omega)⟩

theorem returnDry (x : Nat) : Returns (lane dry x) 39 := by
  let p := Recall.pre align Live.supply
  have h := cleanHigh 70 x
  have e := route h.1 (holdHigh 35) (n:=35) (by simp) p
  rw [h.2] at e
  rw [lane,dry,Cycle.combine]
  apply prepend (m:=4) e
  exact ⟨_,(passclear (reset x)).2,Walk.motion passclear (rhythm _) rfl (reset x) _⟩

theorem returnFrom {S : Set15} {x : Nat} (h : low S x)
    (e : ∀v∈S,Live.clear Harvest.go v=true) : Returns (lane refill x) 41 := by
  have m : Watched.Match x (x%32768) (4+Harvest.go.length) :=
    (Watched.initial x 15).restrict (by decide)
  have g := (Live.carry (e _ h) m).1
  rw [lane,refill,Cycle.combine]
  exact prepend (route g (rhythm _) (n:=2) rfl _) (returnDry _)

theorem returnCold {x : Nat} (g : low coldNextEnd x) : Returns (lane refill x) 41 :=
  returnFrom g (by decide +kernel)

theorem returnCut {x : Nat} (g : low cutNextEnd x) : Returns (lane refill x) 41 :=
  returnFrom g (by decide +kernel)

theorem returnLate {x : Nat} (g : low lateEnd x) : Returns (lane refill x) 41 :=
  returnFrom g (by decide +kernel)

theorem fires {x : Nat} (g : low hotNextEnd x) : Strike (lane refill x) 0 :=
  pulse (exposed g _ _ (by decide +kernel)) rfl rfl

end Rule30.ForwardLoom.Harvest
