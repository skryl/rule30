import Rule30.CopperGuardTrackHead

/-!
The last substitution sends the selected high to the table word P.
A selected low leaves one zero. Its final forty raw commands are
independent of the program word. They end in genuine exhaustion.
-/
namespace Rule30.Copper.GuardTrack
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Weave (Machine start input letter cost stream middle slot)
open Track (machine)
open Queue.Flare.Focus.Path (live)
set_option maxRecDepth 8192

def revival (P w : Word) (h : Nat) := schedule P w (h+2)
def finish (P w : Word) (h : Nat) := revival P w h+40
def capacity (P : Word) := 128+24*P.length
variable (P w : Word) {h : Nat}

theorem returns (l : w.length=size h) :
    atCommand P w (revival P w h)=start (table P) (false,Track.emit P (chosen w h)) := by
  rw [revival,runTo,TrackSignal.choose P w h _ l (get w l)]

theorem revived (l : w.length=size h) :
    offset h (h+1)+24≤revival P w h ∧
    revival P w h≤offset h (h+1)+(20+8*P.length)*3 := by
  obtain ⟨a,b,e⟩ := three P w l
  have r : revival P w h=offset h (h+1)+cost (table P) (true,[a,chosen w h,b]) := by
    have v := synchronized P w l (h+1) (Nat.le_refl _)
    rw [schedule] at v
    rw [revival,schedule,Weave.clock,v,show table P=(machine P).compile from rfl,
      Machine.simulated,e]
  rw [r]
  refine ⟨Nat.add_le_add_left ?_ _,Nat.add_le_add_left (substitution _ _) _⟩
  rw [generation,generation,generation]
  omega

theorem small (l : w.length=size h) :
    last h+8<revival P w h ∧ finish P w h+3≤last h+capacity P := by
  have := revived P w l
  unfold last rank finish capacity;omega

theorem width (l : w.length=size h) :
    (atCommand P w (last h)).tape.length≤capacity P := by
  obtain ⟨a,b,e⟩ := selected P w l
  rw [e,List.length_append,Weave.length]
  have := packetBound P true a
  simp only [List.length_cons,List.length_nil,capacity]
  omega

theorem alive {i : Nat} (g : (atCommand P w i).tape≠[]) :
    live (source P) (input w) (i+1) := by
  intro j u q
  have t : CTS.next (atCommand P w j)=atCommand P w j := by
    rw [CTS.next,show (atCommand P w j).tape=[] from q]
  have r (k : Nat) : atCommand P w (j+k)=atCommand P w j := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [←Nat.add_assoc,atCommand,Queue.Flare.Focus.Path.successor]
      exact (congrArg CTS.next ih).trans t
  have y := r (i-j)
  rw [Nat.add_sub_of_le (Nat.le_of_lt_succ u)] at y
  exact g ((congrArg CTS.Config.tape y).trans q)


theorem reached (l : w.length=size h) (g : P≠[]) :
    live (source P) (input w) (revival P w h+1) := by
  apply alive
  rw [returns P w l]
  change input _≠[]
  rw [Ne,Weave.empty]
  cases chosen w h <;> simp [Track.emit,g]

theorem remaining {p : CTS.Program} (c : CTS.Config p) (t : Nat) (l : t<c.tape.length) :
    (iterateSource CTS.next c t).tape≠[] := by
  induction t generalizing c with
  | zero => exact List.length_pos_iff.mp l
  | succ t ih =>
    apply ih (CTS.next c)
    rw [CTS.next]
    cases e : c.tape with
    | nil => simp [e] at l
    | cons a u =>
      rw [e,List.length_cons] at l
      cases a <;> simp <;> omega

theorem twenty (a : Bool) :
    iterateSource CTS.next (start (table P) (a,[false])) 20=
      start (table P) ((machine P).turn (a,[false])) := by
  have e := Weave.step (table P) (a,[false])
  have t : cost (table P) (a,[false])=20 := by cases a <;> rfl
  rw [t,table, Machine.exactly] at e
  exact e

theorem forty (l : w.length=size h) (z : chosen w h=false) :
    live (source P) (input w) (finish P w h) ∧
    (atCommand P w (finish P w h)).tape=[] := by
  have e (j : Nat) :
      atCommand P w (revival P w h+j)=
        iterateSource CTS.next (start (table P) (false,[false])) j := by
    rw [atCommand,Queue.Flare.Focus.Path.state,Code.plus]
    have v := returns P w l
    rw [atCommand,Queue.Flare.Focus.Path.state,z] at v
    rw [v]
    rfl
  refine ⟨alive P w (i:=revival P w h+39) ?_,?_⟩
  · rw [e,show 39=20+(8+11) by rfl,Code.plus,twenty,
      show (machine P).turn (false,[false])=(true,[false]) from rfl,Code.plus,readOne]
    apply remaining
    exact (show 11<12 from by decide)
  rw [finish,e,show 40=20+20 by rfl,Code.plus,twenty,
    show (machine P).turn (false,[false])=(true,[false]) from rfl,twenty]
  rfl

end Rule30.Copper.GuardTrack
