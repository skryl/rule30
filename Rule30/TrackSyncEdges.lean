import Rule30.TrackSyncContact

/-! At a fixed width, the raw message remains recoverable
from the initial row itself, even without the chosen odd factor. -/
namespace Rule30.TrackSync
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Queue.Tower.Sentry.Canal
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
open TrackBeacon (Word tip queue)
set_option Elab.async false
set_option maxRecDepth 5500

open Queue.Flare.Focus (train rawOrigin)
open Solo.Gate (entry bound)
open Ruler (frame)

def Last (x : Row) (i : Int) := x i=true ∧ ∀j>i,x j=false

theorem Last.unique {x : Row} {i j : Int} (a : Last x i) (b : Last x j) : i=j := by
  rcases Int.lt_trichotomy i j with e|e|e
  · have z := a.2 j e;rw [b.1] at z;cases z
  · exact e
  have z := b.2 i e;rw [a.1] at z;cases z

theorem edge (u : Word) (r : Nat) :
    Last ((rawOrigin u).row r) (↑u.length+1) := by
  have f : ∀i>(↑u.length:Int)+1,(train u).seed i=false := HeadSplit.above _ _
  have g : (train u).seed (↑u.length+1)=true := by
    unfold train HeadSplit.bare
    simp [HeadSplit.header]
  rw [Clock.row,show (rawOrigin u).x=frame (train u).seed 1 from rfl,←Ruler.add]
  exact ⟨(Rotor.Front.Pair.Compass.Pulse.dark f _).1.trans g,(Rotor.Front.Pair.Compass.Pulse.dark f _).2⟩

theorem endOf (c : Clock) (i : Int) (s : Last c.x i) (l : c.d≤i)
    (j t n o : Nat) (p : c.P=2^o) :
    let d := Landing.clock c j t n o p
    Last d.x (d.d+(i-c.d)) := by
  have a : c.tap j≤c.d := by unfold Clock.tap;omega
  change Last (Landing.board c j t n) (entry t n+(c.d-c.tap j)+(i-c.d))
  rw [Landing.board]
  constructor
  · rw [Solo.Gate.upper _ _ _ _ (by omega),Landing.source]
    exact (congrArg c.x (show entry t n+(c.d-c.tap j)+(i-c.d)-entry t n+c.tap j=i by omega)).trans s.1
  intro k hk
  rw [Solo.Gate.upper _ _ _ _ (by omega),Landing.source]
  exact s.2 _ (by omega)

variable (h : Nat) (w : Word) (n : Nat)

theorem agedEdge (u : Word) (r j t n k : Nat)
    (p : (Queue.Flare.Focus.age (rawOrigin u) r).P=2^k) :
    let c := Landing.clock (Queue.Flare.Focus.age (rawOrigin u) r) j t n k p
    Last c.x (c.d+(↑u.length+1)) := by
  let q := Queue.Flare.Focus.age (rawOrigin u) r
  have d : q.d=0 := rfl
  have a : Last q.x (↑u.length+1) := edge u r
  have e := endOf q _ a (by rw [d];omega) j t n _ p
  dsimp only at e
  rw [d,Int.sub_zero] at e
  exact e

theorem east : Last (mount h w n).x ((mount h w n).d+(↑(message w).length+1)) :=
  agedEdge (message w) (factor h w*start w) (pin h) (due h) n _ (preparedPower h w)

theorem west :
    ∀i<bound (due h) n,(computer h w n).x i=Quick.Seven.Library.Steer.wall 0 i :=
  Solo.Gate.lower _ _ _

theorem recover {u v : Word} {a b : Bool} (g : Good h u a) (f : Good h v b)
    (e : (computer h u n).x=(computer h v n).x) : u=v := by
  change (mount h u n).x=(mount h v n).x at e
  have l : (message u).length=(message v).length := by
    rw [message,message,List.length_append,List.length_append,g.1,f.1]
  have z := east h u n
  rw [e,l] at z
  have d := z.unique (east h v n)
  have same : (mount h u n).d=(mount h v n).d := by omega
  have p := recorded h u n
  have q := recorded h v n
  rw [Clock.table,e,l,same,g.period] at p
  rw [Clock.table,f.period] at q
  exact List.append_cancel_left (p.symm.trans q : Queue.Fast.raw table++u=Queue.Fast.raw table++v)

end Rule30.TrackSync
