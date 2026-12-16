import Rule30.QueueDialSerialPath

/-! Every diagnostic history has the undisturbed clock until decision. A high gives the same first report date and a low keeps that Flare.Mill.Socket.clock forever. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Serial
open Pulse (Word)
open Fast (Clock raw shape)
open Ruler (frame)
open Flare (bit Base)
open Flare.Focus.Path (live)
open Flare.Mill (trace double splice)
open Flare.Mill.Socket (Hit Quiet)
open Binary (age parse Move elapsed)
open QueueVeto.Compare (Pairs)
open ForwardLoom.Bobbin.Fifo
open QueueVeto.Clash (flatten decode)
local notation "bob" => ForwardLoom.Bobbin.source
local notation "steps" => HiddenTile.Ivy.Fifo.line bob
local notation "sameBits" => QueueVeto.Compare.same
set_option maxRecDepth 12000
set_option maxHeartbeats 50000

open Weft (index rank tape layout row start visit place anchor launch due)
open Weft (gap enough contact cell value altered column meeting)
open Surge (cross)
open Flare.Cut (PulseAt)
open Flare.Mill (slide slideRun slideWord)




def observation (u : Pairs) (f : Nat → Bool) (i t : Nat) := path u f i t 2

variable (u : Pairs) (f : Nat → Bool) (i : Nat)

theorem phase : (38+base u i+39*↑(date u i))%143=47 := by
  have := Weft.base u
  unfold date base;omega

theorem arrival : (Weft.due u:Int)=↑(date u i)+2*base u i-1 := by
  unfold Weft.due date Weft.launch base Weft.anchor Lead.anchor Lead.pin Lead.due
  omega

theorem early (l : 160≤base u i) (t : Nat) (v : t<date u i) :
    observation u f i t=Flare.Mill.Socket.clock t := by
  induction i with
  | zero =>
    rw [observation,path]
    cases h : sameBits u
    · exact ((Weft.route u).2.2 h).1 _
    have e := arrival u 0
    exact ((Weft.route u).2.1 h).1.1 t (by omega)
  | succ i ih =>
    have k : 160≤base u i := by unfold base at *;omega
    rw [observation]
    by_cases e : t<date u i
    · rw [before _ _ _ _ (by unfold whenAt;omega)]
      exact ih k e
    let d := t-date u i
    have a : d<156 := by unfold d date at *;omega
    have g := quiet (stored u f i) (f i) k (date u i) (phase u i) d a
    rw [show t=date u i+d by unfold d;omega,←g]
    split
    · rw [before _ _ _ _ (by unfold whenAt;omega),future]
    rw [show date u i+d=whenAt u i+(d-134) by unfold whenAt;omega,after]

theorem low (l : 160≤base u i) (h : answer u f i=false) :
    Quiet (observation u f i) := by
  intro t
  by_cases v : t<date u i
  · exact early u f i l _ v
  have z := stored u f i
  rw [h,Carry,if_neg (by decide)] at z
  rw [observation,show t=date u i+(t-date u i) by omega,future,z _ _ (by omega),Flare.Mill.Socket.clock]
  have := phase u i
  exact Flare.same (by omega)

private theorem wave {x : Row} {a : Int} (h : PulseAt x a false) (t : Nat) :
    Flare.Wave (run x t) a t := by
  have y : Flare.Wave x a 0 := by
    rw [Flare.Wave,show Flare.center a 0=a by simp [Flare.center]]
    refine ⟨h.1,?_⟩
    rw [←Flare.Port.shrink _ _ 10 5 (by decide),h.2]
    decide
  simpa only [Nat.zero_add] using y.run t

private theorem pulseHit (p : Nat → Row) (D T n : Nat)
    (h : ∀t<T,p t 2=Flare.Mill.Socket.clock t)
    (w : ∀t,T≤t → Flare.Wave (p t) (Flare.site n) (t-T))
    (a : (D:Int)=↑T+2*Flare.site n-1)
    (r : (38+Flare.site n+39*↑T)%143=47)
    (y : Flare.Mill.Socket.clock D=true) (s : Flare.Mill.Socket.clock (D-1)=false) :
    Hit (fun t => p t 2) D := by
  unfold Flare.site at a r
  refine ⟨?_,?_,y,by omega,s⟩
  · intro t e
    by_cases g : t<T
    · exact h t g
    change p t 2=_
    by_cases b : t=D-1
    · rw [b,s]
      exact Flare.Column.contact (w (D-1) (by omega)) (by unfold Flare.flightTime;omega)
    rw [Flare.Column.incoming (w t (by omega)) (by unfold Flare.flightTime;omega),
      Flare.Column.idle,Flare.Mill.Socket.clock]
    exact Flare.same (by unfold Flare.Column.offset Flare.site;omega)
  exact Flare.Column.contact (w D (by omega)) (by unfold Flare.flightTime;omega)

theorem report (l : 160≤base u i) (h : answer u f i=true) :
    Hit (observation u f i) (Weft.due u) := by
  have z := stored u f i
  rw [h,Carry,if_pos rfl] at z
  let n := (base u i-9).toNat/13
  have a : base u i=Flare.site n := by
    unfold Flare.site n base Weft.anchor Lead.anchor Lead.pin at *
    omega
  rw [a] at z
  have w (t : Nat) (g : date u i≤t) :
      Flare.Wave (path u f i t) (Flare.site n) (t-date u i) := by
    have e := future u f i (t-date u i)
    rw [Nat.add_sub_of_le g] at e
    rw [e]
    exact wave z _
  have r := arrival u i
  have p := phase u i
  have y : Flare.Mill.Socket.clock (Weft.due u)=true := by
    rw [Flare.Mill.Socket.clock,Flare.same (j:=40+39*17) (by unfold Weft.due Weft.opening Weft.delay Lead.cost Lead.due;omega)]
    decide
  have s : Flare.Mill.Socket.clock (Weft.due u-1)=false := by
    rw [Flare.Mill.Socket.clock,Flare.same (j:=40+39*16) (by unfold Weft.due Weft.opening Weft.delay Lead.cost Lead.due;omega)]
    decide
  rw [a] at r p
  exact pulseHit (path u f i) (Weft.due u) (date u i) n (early u f i l) w r p y s

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Serial
