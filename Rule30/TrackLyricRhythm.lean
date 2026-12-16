import Rule30.TrackLyricDense
import Rule30.TrackHeartbeatExternal

/-! A finite timeout cannot be renewed only near real command times.
On the common-seed, left-edge controls, a dense one-site word also
cannot keep the clock alive, even with grace intervals for commands.
These restrictions leave a sparse vertical word on an active west. -/
namespace Rule30.TrackLyric.Dense
open TrackHeartbeat
open Copper.GuardForever (away start)
open DoubleRelay.Bobbin.Track.Latch (Emitter)
open DoubleRelay.Bobbin.Track.Latch.Clock (trace)
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 650000

variable {x : Row} {i : Int} {w : Nat → Bool} {L g T W : Nat} {f : Nat → Nat}

theorem carries (o : Ordered f) (r : Sparse f) (positive : 0<g) (long : 2*g≤L+1)
    (h : repeats x i w L g T (fun s => Near f s W)) : Carries x i := by
  obtain ⟨p,u,_,a⟩ := rhythm h positive long
  refine ⟨f,p,W+g,T+g,o,r,u,fun t l ne => ?_⟩
  obtain ⟨s,b,c,j,d,e⟩ := a t l ne
  exact ⟨j,by omega,by omega⟩

def Misses (x : Row) (i : Int) :=
  ∀(w : Nat → Bool) (L g T W : Nat) (f : Nat → Nat),
    Ordered f → Sparse f → 0<g → 2*g≤L+1 →
    ∃s,T≤s ∧ ¬Near f s W ∧ ∀a,s≤a → a<s+g → ¬seen x i w L a

theorem live {A : Family} (d : A.HasEdge) (i : Int) (n : Nat) :
    ∃m,n≤m ∧ ¬Halts (Two.step away) (Two.stopped away) (start m) ∧
      Misses (A.row away (start m)) i := by
  obtain ⟨m,l,h,e⟩ := d.live i n
  refine ⟨m,l,h,fun w L g T W f o r p q => ?_⟩
  apply Classical.byContradiction
  intro never
  apply e
  apply carries (w:=w) (T:=T) (W:=W) o r p q
  intro s a b
  apply Classical.byContradiction
  exact fun z => never ⟨s,a,b,fun k l u j => z ⟨k,l,u,j⟩⟩

theorem queue (i : Int) (n : Nat) :
    ∃m,n≤m ∧ ¬Halts (Two.step away) (Two.stopped away) (start m) ∧
      Misses (latchQueue.row away (start m)) i :=
  live latchQueueEdge i n

/-- The update rule is arbitrary, as long as every refresh is
within fixed tolerance of a physical launch or read. Even a
timeout growing as long as the entire elapsed time can fail. -/
theorem timeout (o : Ordered f) (r : Sparse f) (refresh : Nat → Prop)
    (W T C : Nat) (h : ∀t,T≤t → refresh t → Near f t W) :
    ∃s,T≤s ∧ ∀t,s≤t → t≤2*s+C → ¬refresh t := by
  apply Classical.byContradiction
  intro never
  apply gapPair o o r r C W T
  intro s b
  apply Classical.byContradiction
  intro empty
  exact never ⟨s,b,fun t l u y => empty ⟨t,l,u,Or.inl (h t (by omega) y)⟩⟩

theorem missedRefresh {P v : Word} {H : Prop} (e : Emitter P v H)
    (launch : Bool) (refresh : Nat → Prop) (W T C : Nat)
    (h : ∀t,T≤t → refresh t → Near (trace P v launch) t W) :
    ∃s,T≤s ∧ ∀t,s≤t → t≤2*s+C → ¬refresh t :=
  timeout (ordered P v launch) (rare e launch) refresh W T C h

end Rule30.TrackLyric.Dense
