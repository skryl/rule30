import Rule30.CompassQueueLampSetup

/-! The receiver's eventual period-816 left exterior gives a live
dyadic clock at all depths. A single residue, 500, works for every
program header and every dyadic offset. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Lamp
open Ruler (frame)
open Quad.Glider.Lamp (low left hops handover)
open CTS (Program)

theorem past {x : Row} {a : Nat} (h : ∀ n≥a,x (-↑n)=Latched.col n 0)
    (t n : Nat) (g : a+t≤n) : run x t (-↑n)=Latched.col n t := by
  induction t generalizing n with
  | zero => exact h n (by omega)
  | succ t ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [run,step,show -↑(n+1:Nat)-1= -↑(n+2:Nat) by omega,
        show -↑(n+1:Nat)+1= -↑n by omega,ih _ (by omega),ih _ (by omega),ih _ (by omega),
        Latched.backward (n+1)]
      change localRule (localRule _ _ (Latched.col n t)) _ _=_
      exact Quad.Glider.Courier.cancel ..

theorem repeats (n k t : Nat) (h : 296≤n) :
    Latched.col (n+816*k) t=Latched.col n t := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show n+816*(k+1)=n+816*k+816 by omega,Latched.col,
      Latched.periodic _ (by omega)]
    exact ih

def phase (r : Nat) :=
  r=16 ∨ r=32 ∨ r=64 ∨ r=128 ∨ r=256 ∨ r=512 ∨ r=208 ∨ r=416

theorem allowed (j : Nat) : phase (16*2^j%816) := by
  induction j with
  | zero => exact .inl rfl
  | succ j ih => rw [Nat.pow_succ,←Nat.mul_assoc];unfold phase at *;omega

theorem permitted (p : Program) (j : Nat) : phase ((panel p).P*2^j%816) := by
  change phase (2*2^((data p).length+2-3)*2^4*2^j%816)
  rw [Nat.mul_comm _ (2^4),Nat.mul_assoc,show 2^4=16 from rfl,
    Nat.mul_comm 2 (2^_),←Nat.pow_succ,←Nat.pow_add]
  exact allowed _

set_option maxRecDepth 60000 in
set_option maxHeartbeats 12000000 in
private theorem check {r : Nat} (g : phase r) :
    Latched.col (1316-r) r≠Latched.col 500 0 := by
  rcases g with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

def distance (a t : Nat) := 500+816*(a+2*t+1)

theorem changed {x : Row} {a : Nat} (h : ∀ n≥a,x (-↑n)=Latched.col n 0)
    {t : Nat} (g : phase (t%816)) :
    frame x t (-↑(distance a t))≠x (-↑(distance a t)) := by
  have v : a+2*t≤distance a t := by unfold distance;omega
  have y := past h t (distance a t-t) (by omega)
  rw [frame,show -↑(distance a t)+↑t= -↑(distance a t-t:Nat) by omega,y,h _ (by omega),
    show distance a t-t=1316-t%816+816*(a+2*t-t/816) by unfold distance;omega,
    repeats _ _ _ (by omega),distance,repeats _ _ _ (by omega)]
  have z : Latched.col (1316-t%816) t=Latched.col (1316-t%816) (t%816) := by
    rw [Latched.col,Latched.col,Latched.read,Latched.read,
      show t%17=t%816%17 by omega]
  rw [z]
  exact check g

def view (q : Panel) (E k u : Nat) := place (mount q E k u) (-(offset q k u))
def limit (d : Nat) := (-low (d+8)).toNat
def extent (q : Panel) (u j : Nat) :=
  (ray (q.P*u)+↑(distance (limit (q.P*u)) (q.P*2^j))).toNat

theorem original (q : Panel) (E k u : Nat) (i : Int) (h : q.tap k≤i) :
    view q E k u i=q.stream E i := by
  rw [view,place,show i- -(offset q k u)=i+offset q k u by omega]
  exact upper q E k u i h

theorem witness (p : Program) (E k u j : Nat) :
    let q := panel p
    let x := view q E k u
    frame x (q.P*2^j) (q.tap k-↑(extent q u j))≠x (q.tap k-↑(extent q u j)) := by
  let q := panel p
  have h : ∀ n≥limit (q.P*u),mount q E k u (-↑n)=Latched.col n 0 := by
    intro n hn
    rw [settled q E k u _ (by unfold limit at hn;omega),left,
      show (- -(n:Int)).toNat=n by omega]
  have z := changed h (permitted p j)
  have g : 0≤ray (q.P*u) := by unfold ray count hops handover cell base;omega
  have a : q.tap k-↑(extent q u j)- -(offset q k u)=
      -↑(distance (limit (q.P*u)) (q.P*2^j)) := by
    unfold offset extent;omega
  dsimp only [view]
  rw [moved,place,a]
  exact z

def splice (p : Program) (E k u : Nat) : Splice where
  q := panel p
  E := E
  k := k
  u := view (panel p) E k u
  B := extent (panel p) u
  h := original (panel p) E k u
  L := witness p E k u

end Rule30.Rotor.Front.Pair.Compass.Queue.Lamp
