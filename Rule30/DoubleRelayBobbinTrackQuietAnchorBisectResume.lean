import Rule30.DoubleRelayBobbinTrackQuietAnchorBisectFree

/-! The generated marker and its later width-only echoes
are causal for a real command after the common capture. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Bisect
open HiddenTile.Ivy.Fifo (Word line)
open TrackBeacon (clock)
open Axis (Paint Sweep Anti side mass edges major minority)
open Square (stride power base curve vector gate labels surcharge packet Gate weight copies corner)
open Four (source)
open TrackReturn (bisect finds)
open Rotor.Front.Pair.Compass.Queue.Station (armed probe due guarded)
open Watched.Control.Motion.Vault.Ray (Report)
set_option Elab.async false
open HiddenTile.Ivy hiding stride

def retry := 2^98

def state (n : Nat) (w : Word) (x y : Bool) :=
  hands source (56*(n+2)) (view n w x y) (k n)
def nextAt (n : Nat) (w : Word) (x y : Bool) :=
  commandTime (k n) (state n w x y) retry
def held (n : Nat) (w : Word) (x y : Bool) :=
  advance source (k n) (state n w x y) false
def sendAt (n : Nat) (w : Word) (x y : Bool) :=
  commandTime (k n+1) (held n w x y) retry
def lane (n t : Nat) := clock.tap (k n+1)+↑t+Station.shiftBy (k n) (tick n)

theorem margin (n : Nat) : tick n<2^(k n)*(5+8*retry) := by
  have t := Nat.mul_le_mul_left stride (capacity n).1
  rw [show stride*(2*power n)=2*(stride*power n) by ac_rfl,Square.relation,Nat.pow_add] at t
  rw [tick,base,Nat.pow_add,retry,k]
  have h := Nat.two_pow_pos (Square.span n)
  omega

theorem payload (n : Nat) : (Fifo.table source (k n+1)).length=32 := by
  have h : (k n+1)%8=1 := by unfold k Square.span;omega
  have e : Fifo.cursor source (k n+1)=⟨1,by decide⟩ := Fin.ext h
  rw [Fifo.table,e];rfl

variable {n : Nat} {w : Word} (l : w∈packets n) (x y : Bool)
local notation "K" => k n
local notation "T" => tick n
local notation "W" => input n w x y
local notation "Z" => installed n w x y
local notation "D" => result n x y
local notation "U" => opening n w x y
include l
local notation "R" => nextAt n w x y
local notation "S" => sendAt n w x y
local notation "E" => edited (n:=n) (w:=w) x y

theorem flags :
    bit source (List.length W) (board W) K=false ∧
    bit source (List.length W) (board W) (K+1)=D := by
  rw [exact_bits,exact_bits,Fifo.tick,tape l]
  unfold weight result
  generalize (settings n).a=a
  generalize (settings n).b=b
  cases a <;> cases b <;> cases x <;> cases y <;> constructor <;> rfl

theorem resumed :
    R=Anchor.command source (List.length W) (board W) K retry ∧
    S=Anchor.command source (List.length W) (board W) (K+1) retry := by
  rw [nextAt,sendAt,held,state,view,←widthAt l x y,Station.same _ _ _ _ (by omega : K≤K+2)]
  constructor
  · rfl
  rw [Anchor.command,hands]
  exact congrArg (fun x => commandTime (K+1) (advance source K
    (hands source (List.length W) (board W) K) x) retry) (flags l x y).1.symm

theorem interval : U<T ∧ T<R ∧ R<S ∧ run Z R (lane n R)=false ∧ run Z S (pos n S)=D := by
  have g : T<R := by
    rw [nextAt,command_formula]
    exact Nat.lt_of_lt_of_le (margin n) (Nat.le_add_left _ _)
  obtain ⟨h,e⟩ := resumed l x y
  refine ⟨Nat.lt_trans (prior l x y).1 (prior l x y).2.1,g,?_,?_,?_⟩
  · rw [h,e]
    exact strict _ _ _ _ (Nat.lt_succ_self _)
  · rw [h]
    exact (Station.retained W K T _ _ (Int.le_of_lt (clock.decrease (K+1)))).trans
      ((reads _ _ _ _).trans (flags l x y).1)
  rw [e,onRay]
  exact (reads _ _ _ _).trans (flags l x y).2


theorem changed {u : Nat} (h : u≤T) :
    run (turnAt n Z u) (R-u) (lane n R)=false ∧
    run (turnAt n Z u) (S-u) (pos n S)= !D := by
  obtain ⟨_,v,r,xh,yh⟩ := interval l x y
  have g : pos n R<lane n R := by
    have t : clock.tap (K+2)<clock.tap (K+1) := clock.decrease (K+1)
    unfold pos lane Station.shiftBy Station.cutAt
    omega
  have e := Bool.eq_not_of_ne (fringe n Z (show u≤S by omega)).1
  rw [yh] at e
  exact ⟨((fringe n Z (show u≤R by omega)).2 _ g).trans xh,e⟩

theorem dispatch {u : Nat} (h : u≤T) :
    let q := held n w x y
    let x0 := run Z S (pos n S)
    let y0 := run (turnAt n Z u) (S-u) (pos n S)
    (advance source (K+1) q x0).extent=q.extent+(if D then 32 else 0) ∧
    (advance source (K+1) q y0).extent=q.extent+(if D then 0 else 32) := by
  dsimp only
  rw [(interval l x y).2.2.2.2,(changed l x y h).2]
  cases D <;> simp [advance,payload]

theorem reroute :
    let q := held n w x y
    let v := trigger n
    let act := fun b => (advance source (K+1) q b).extent
    let a := act (run Z S (pos n S))
    let b := act (run (turnAt n Z U) (S-U) (pos n S))
    let c := act (run (turnAt n Z v) (S-v) (pos n S))
    let d := act (run (repair n Z U v) (S-v) (pos n S))
    b=c ∧ d=a ∧ (a+32=b ∨ b+32=a) := by
  obtain ⟨e,f,_⟩ := prior l x y
  obtain ⟨g,h,t,_⟩ := interval l x y
  dsimp only
  rw [(changed l x y (Nat.le_of_lt f)).2,(changed l x y (Nat.le_of_lt g)).2,
    neutralized n Z (Nat.le_of_lt e) (show trigger n≤S by omega) _ (Int.le_refl _),
    (interval l x y).2.2.2.2]
  cases D <;> simp [advance,payload]

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Bisect
