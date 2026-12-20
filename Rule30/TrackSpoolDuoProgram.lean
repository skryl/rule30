import Rule30.TrackSpoolDuoMiddle

/-! Direct sampling of the initial frame and two complete
command outputs. The prefixes and terminal bits used here are
physical reads, including the choice between the two strips. -/
namespace Rule30.TrackSpool.Duo
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin Track
open Quad (Q)
set_option Elab.async false
set_option maxHeartbeats 1700000

variable {α : Type} (a : Alphabet α) (c : Controller α)

def loaded (x : Row) (s : Nat) (z : Int) (n : Nat) :=
  display a (radius a c) x s (z-8) (original a c) n

def command (x : Row) (s : Nat) (z : Int) (n : Nat) : Mode :=
  let k := Middle.read a (radius a c) x s (z-8) (fun _ t => tag (label c t))
  ⟨untag k,Middle.flag x s z a c n⟩
def generated (x : Row) (s : Nat) (z : Int) (n : Nat) :=
  let m := command a c x s z n
  Middle.display a (radius a c) x s (atStrip a c z n m.broadcast) (writeAt a c m) n

def prior (x : Row) (s : Nat) (z : Int) (n : Nat) : Mode :=
  let k := read a (radius a c) x s (z-8) (initialMode c)
  ⟨untag k,cursor x s z a c n false false⟩
def current (x : Row) (s : Nat) (z : Int) (n : Nat) (m : Mode) : Mode :=
  let k := read a (radius a c) x s (z-8) (nextMode a c m)
  ⟨untag k,cursor x s z a c n m.broadcast true⟩
def reused (x : Row) (s : Nat) (z : Int) (n : Nat) :=
  let m := prior a c x s z n
  let u := current a c x s z n m
  display a (radius a c) x s (atStrip a c z n m.broadcast) (secondTable a c m u) n

variable {a c} {v : List (Sym α)} {t : Sym α} {w : List α}
  {x : Row} {s : Nat} {z : Int}

theorem input (d : ReadyAt a c x s z v) : loaded a c (run x s) s z v.length=a.raw c v := by
  have e (q : Q) (u : List (Sym α)) :
      output (action a c false) (original a c) q u=a.raw c u := by
    induction u generalizing q with
    | nil => rfl
    | cons b u ih => rw [output,ih];rfl
  exact (complete (prepared d false) (initialFits _ _)).trans (e _ _)

theorem firstMode (d : ReadyAt a c x s z (t::v)) (h : Packed true w (t::v)) (l : t≠.junk) :
    command a c (run x (s+1)) s z (t::v).length=mode c w (t::v) := by
  have b : Middle.Fits (fun _ t => tag (label c t)) (radius a c) :=
    fun _ u => controlFits a c zero u
  have p := Middle.decoded (first (prepared d false)) b
  rw [atStrip,if_neg Bool.false_ne_true] at p
  simp only [command,p,tagged,Middle.terminal d]
  exact congrArg (fun k => Mode.mk k _) (firstKind c h l)

theorem lateMode (d : ReadyAt a c x s z (t::v)) (h : Packed true w (t::v)) (l : t≠.junk) :
    prior a c (run x s) s z (t::v).length=mode c w (t::v) := by
  have p := decoded (first (prepared d false)) (controlFits _ _)
  rw [atStrip,if_neg Bool.false_ne_true] at p
  simp only [prior,p,initialMode,tagged,returned d,Quad.cursor,Bool.false_eq_true,↓reduceIte,low]
  exact congrArg (fun k => Mode.mk k _) (firstKind c h l)

theorem liveMode (d : ReadyAt a c x s z (t::v)) (h : Packed true w (t::v)) (l : t≠.junk)
    (g : Ready c w) :
    let m := mode c w (t::v)
    let u := nextFrame a c m (t::v)
    current a c (run x s) s z (t::v).length m=⟨headline c u,carry c false u⟩ := by
  intro m u
  have p := decoded (first (prepared d false)) (nextFits a c m)
  rw [atStrip,if_neg Bool.false_ne_true] at p
  have k : Aligned c m.kind (t::v) := uniform h g.2.1
  simp only [current,p,opening a c m l v,returned d,Quad.cursor,↓reduceIte,high a c m _ k]
  rfl

theorem firstImage (d : ReadyAt a c x s z (t::v)) (h : Packed true w (t::v)) (l : t≠.junk) :
    generated a c (run x (s+1)) s z (t::v).length=image a c (mode c w (t::v)) (t::v) := by
  let m := mode c w (t::v)
  have f : Middle.Fits (writeAt a c m) (radius a c) :=
    fun b u => firstFits a c m ⟨b,false⟩ u
  simp only [generated,firstMode d h l]
  exact (Middle.complete (prepared d m.broadcast) f).trans (one _ _ m _ _ _)

theorem secondImage (d : ReadyAt a c x s z (t::v)) (h : Packed true w (t::v))
    (l : t≠.junk) (g : Ready c w) :
    let m := mode c w (t::v)
    let u := nextFrame a c m (t::v)
    reused a c (run x s) s z (t::v).length=image a c ⟨headline c u,carry c false u⟩ u := by
  intro m u
  let n := Mode.mk (headline c u) (carry c false u)
  have k : Aligned c m.kind (t::v) := uniform h g.2.1
  simp only [reused,lateMode d h l,liveMode d h l g]
  exact (complete (prepared d m.broadcast) (secondFits a c m n)).trans (two _ _ m n zero k)

end Rule30.TrackSpool.Duo
