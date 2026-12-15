import Rule30.ForwardLoomSieveGate

/-! Western restoration, the stationary receiver, and a causal
one-cell edit at the original incoming bit. -/
namespace Rule30.ForwardLoom.Sieve.Gate
open HiddenTile
open Mirror (Test Report)
open Ruler (frame)
open Weave (pair)
open Fir (view)

variable {x : Row} {t : Nat} {vs : List Test}

def date (q t : Nat) := t+(duration q+12965)
def cell (q t : Nat) := pin q-Elm.site (date q t)
def board (x : Row) (q t : Nat) := view x (Elm.site (date q t))

theorem Ready.trace (g : Ready x vs) (h : vs.length≤Mirror.count vs)
    (i u : Nat) (eq : i+u=duration vs.length) :
    ∀ k : Nat, frame x i (-↑(duration vs.length)-↑k-1)=
      Mirror.rewind west (phase vs.length+i) u k := by
  induction i generalizing u with
  | zero =>
    rw [Ruler.origin,Nat.add_zero,show u=duration vs.length by omega]
    intro k
    rw [g _ (by have := bound vs.length;omega),panel,if_pos (by omega)]
    congr 1
    omega
  | succ i ih =>
    have z := ih (u+1) (by omega)
    rw [←Nat.add_assoc]
    exact Scale.recover (g.soon h (by omega))
      (y:=Mirror.rewind west (phase vs.length+i+1) u) z

theorem Ready.western (g : Ready x vs) (h : vs.length≤Mirror.count vs) :
    Elm.Loaded menu 0 0 (run x (duration vs.length)) := by
  intro i hi
  have z := g.trace h (duration vs.length) 0 rfl (-i-1).toNat
  rw [frame,show -↑(duration vs.length)-↑(-i-1).toNat-1+↑(duration vs.length)=i by omega,
    Mirror.rewind] at z
  dsimp only at z
  rw [show -↑(-i-1).toNat-1=i by omega] at z
  exact z

theorem Ready.sent (g : Ready x vs) (h : vs.length≤Mirror.count vs) :
    Elm.Output (run x) (duration vs.length+12965) (value vs (x (pin vs.length))) := by
  have a (b : Bool) : (menu 0).use (!b)=b := by cases b <;> rfl
  have z := (g.western h).deliver
  rw [g.read h,a,←run_add] at z
  exact z

theorem Ready.edited (g : Ready x vs) : Ready (Mast.flip x (pin vs.length)) vs := by
  intro i hi
  rw [Mast.flip,if_neg (by omega),g _ hi,lower _ _ _ hi]

theorem Ready.output (g : Ready (run x t) vs) (h : vs.length≤Mirror.count vs) :
    Elm.Output (run x) (date vs.length t) (value vs (run x t (pin vs.length))) := by
  have z := g.sent h
  rw [Elm.Output,←run_add] at z
  exact z

theorem Ready.signal (g : Ready (run x t) vs) (h : vs.length≤Mirror.count vs) :
    Report (run (board x vs.length t)) (date vs.length t) (value vs (run x t (pin vs.length))) := by
  have e : run (board x vs.length t)=Elm.look (run x) (date vs.length t) := by
    funext u;rw [board,Fir.view_run];rfl
  rw [e]
  exact Mirror.report (by unfold date;omega) (g.output h).station

theorem Ready.veto (g : Ready (run x t) vs) (h : vs.length≤Mirror.count vs) :
    Report (Alder.change (board x vs.length t) t (cell vs.length t))
      (date vs.length t) (value vs (!(run x t (pin vs.length)))) := by
  have z := g.edited.sent h
  have q : Elm.Output (Alder.change x t (pin vs.length)) (date vs.length t)
      (value vs (!(run x t (pin vs.length)))) := by
    rw [Elm.Output,date,Alder.change,if_neg (by omega),Nat.add_sub_cancel_left]
    rw [Mast.flip,if_pos rfl] at z
    exact z
  have s := (g.output h).modified q (by unfold date;omega) (by have := bound vs.length;omega)
  have e : Alder.change (board x vs.length t) t (cell vs.length t)=
      Elm.look (Alder.change x t (pin vs.length)) (date vs.length t) := by
    funext u
    rw [board,cell,show pin vs.length-Elm.site (date vs.length t)=
      -Elm.site (date vs.length t)+pin vs.length by omega,Mirror.changed]
    rfl
  rw [e]
  exact Mirror.report (by unfold date;omega) s

end Rule30.ForwardLoom.Sieve.Gate
