import Rule30.ForwardLoomBraidBell110LinkArrival

namespace Rule30.ForwardLoom.Braid.Bell110Dock.East.Link.Ladder
open Rule30.HiddenTile
open Pulse110 (Phase stored)
open Bell110 (Ready lap)
open Rule30.Packet (Has agree)
open Routing.Op (LeftEq readied)
open Holly.Home (low pulse label rail)
open Rotor.Front.Pair.Compass (stock)

/-! The last command reads the same three sites as the repeated command.
Its western continuation is the low carrier. -/
def program : Nat → Row
  | 0 => hold
  | n+1 => cycle (program n)

def install (n : Nat) (east : Row) : Row := fun i =>
  if i< -9 then program n (i+9) else if i<0 then decide (i= -1) else east i

def Waiting (x : Row) (n : Nat) := LeftEq (view x (-9)) (program n) ∧ Hold x true

variable {x : Row} {n k : Nat} {i : Int}

theorem init (n : Nat) (east : Row) : Waiting (install n east) n := by
  refine ⟨?_,?_,by simp [install]⟩
  · intro j l
    rw [view,install,if_pos (by omega),show (-9:Int)+j+9=j by omega]
  intro i g
  change (0:Nat).testBit i=install n east (-9+(0+↑i))
  rw [install,if_neg (by omega),if_pos (by omega),decide_eq_false (by omega)]
  simp

theorem Waiting.last (h : Waiting x 0) : Station x true :=
  ⟨h.1,h.2.1,fun _ => h.2.2,fun q => nomatch q⟩

theorem Waiting.next (h : Waiting x (n+1)) :
    LeftEq (view (run x period) (-9)) (program n) ∧ Hold (run x period) (!(read (face x))) :=
  Round.next (y:=program n) ⟨h.1,h.2⟩

theorem Waiting.pass (h : Waiting x (n+1)) (e : read (face x)=false) :
    Waiting (run x period) n := by
  have a := h.next
  rw [e] at a
  exact a

theorem Waiting.final (h : Waiting x n) (s : Silent x n) :
    Station (run x (period*n)) true := by
  induction n generalizing x with
  | zero => simpa [run] using h.last
  | succ n ih =>
    have e := s 0 (by omega)
    simp only [probe,Nat.mul_zero,run] at e
    rw [Nat.mul_succ,Nat.add_comm,run_add]
    apply ih (h.pass e)
    intro j u
    have a := s (j+1) (by omega)
    rw [probe,Nat.mul_succ,Nat.add_comm,run_add] at a
    exact a

theorem finalCommon (u : -10042≤i) (l : i<0) : hold i=cycle deck i := by
  apply Twig.opSame Bell110.safeReceive l
  intro a p q
  apply Twig.opSame safeOut q
  intro b r s
  change i+↑(31:Nat)≤a at p
  change a+↑(28:Nat)≤b at r
  apply Holly.Home.batchSame _ Holly.Home.outgoing s
  intro c t v
  change b+19*↑(25:Nat)≤c at t
  rw [Holly.Home.cold,Holly.Home.cold]
  split
  · apply Birch.sameUnder _ _ _ _ (by omega)
    intro d g j
    rw [Fir.view,Fir.view,panel,arm,if_neg (by omega),if_neg (by omega)]
  rfl

theorem common (n : Nat) (u : -10042-10079*↑n≤i) (l : i<0) :
    program n i=deck i := by
  rw [installed i l]
  induction n generalizing i with
  | zero => exact finalCommon (by omega) l
  | succ n ih =>
    apply cycleSame l
    intro j p q
    exact (ih (by omega) q).trans (installed j q).symm

theorem shared (n : Nat) (east : Row) (a : -10051-↑(period*n:Nat)≤i) :
    install n east i=board east i := by
  rw [install,board]
  split
  · exact common n (by unfold period at *;omega) (by omega)
  rfl

end Rule30.ForwardLoom.Braid.Bell110Dock.East.Link.Ladder
