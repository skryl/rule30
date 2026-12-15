import Rule30.DoubleTapeStrideCross

/-!
A true/false experiment with no programs or post-launch edits.
The marker alone continues eastward. The pulse alone emits a
westward head on a recurrent portion of its wake. When both are
present the eastward marker changes track and cancels that head.
The nonlinear response travels west at six sites per 41 ticks.

The controlled interval is unbounded across the family. Its
guaranteed size grows only logarithmically with the initial gap.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Stride.Echo
open Ruler
set_option Elab.async false

def westTime (k : Nat) := 361+41*k
def westRay (k : Nat) : Int := -436-47*k
def site (n k : Nat) : Int := time n-75-6*k
def eastTime (k : Nat) := 42+10*k
def eastRay (k : Nat) : Int := -63-9*k
def horizon (k : Nat) := 430+47*k
def spacing (k : Nat) := 2^horizon k

variable {x : Row} {n w k : Nat}

theorem joined.read (x : Row) (n w u : Nat) (j : Int) (lo : edge w≤j) :
    frame (drive x) (time n+u) j=frame (joined x n w) u j := by
  rw [add]
  apply same _ u j lo
  intro r l
  rw [joined,if_neg (by omega)]

theorem Wait.solo (p : Wait n w) (u : Nat) (i : Int) (lo : edge w≤i) :
    frame pulse (time n+u) i=frame pulse u i := by
  rw [add]
  exact same p.recur u i lo

theorem Flight.newLane (h : Flight x n) (p : Wait n w) (room : 10≤w) (k : Nat) :
    Lane .right (frame (joined x n w) (eastTime k)) (eastTime k) (eastRay k) := by
  have a := ((Echo.contact.right (h.contact p room)).right k).1
  rwa [←add] at a

/-- At time T+42+10k the new marker's departure is at T−18+k.
The incoming trajectory extrapolates to T+11/5+k at that time. -/
theorem Flight.moved (h : Flight x n) (p : Wait n w) (room : 57+9*k≤w) :
    Fits (run (drive x) (time n+eastTime k)) (time n-21+k) 5 17 := by
  intro i hi
  have q := (h.newLane p (by omega) k).2.1.1 i hi
  rw [←joined.read _ _ _ _ _ (by unfold edge eastRay;omega),frame,
    show eastRay k+↑i+↑(time n+eastTime k:Nat)=↑(time n)-21+↑k+↑i by
      unfold eastRay eastTime;omega] at q
  exact q

private theorem background {t : Nat} {b i : Int} (y : Row)
    (h : Lane .right (frame y t) t b) (n r u : Nat)
    (start : t=time n+u) (early : u≤westTime k) (late : westTime k<u+10*r)
    (hi : i<b-9*r+2) :
    frame y (time n+westTime k) i=stock (westTime k) i := by
  have a := (h.right r).2 (westTime k-u) (by omega) i hi
  rw [←add,show t+(westTime k-u)=time n+westTime k by omega] at a
  rw [a,stock,stock]
  exact bit.same (by unfold time;omega)

theorem Flight.clean (h : Flight x n) (p : Wait n w) (room : 10≤w)
    (i : Int) (lo : edge w≤i) (hi : i<westRay k+25) :
    frame (drive x) (time n+westTime k) i=stock (westTime k) i ∧
    frame x (time n+westTime k) i=stock (westTime k) i := by
  unfold westRay at hi
  constructor
  · rw [joined.read _ _ _ _ _ lo]
    have q := Echo.contact.right (h.contact p room)
    have a := (q.right (32+5*k)).2 (westTime k-42) (by unfold westTime;omega) i (by omega)
    rwa [←add,show 42+(westTime k-42)=westTime k by unfold westTime;omega] at a
  exact background x h.arrive.1 n (37+5*k) 0 (by omega) (by omega)
    (by unfold westTime;omega) (by omega)

theorem pulse.west (k : Nat) :
    Lane .left (frame pulse (westTime k)) (westTime k) (westRay k) := by
  have e := (pulse.left.left k).1
  rwa [←add] at e

theorem Flight.seam (h : Flight x n) (p : Wait n w) (room : horizon k≤w)
    (i : Int) (lo : edge w≤i) (hi : i<westRay k) :
    frame (drive x) (time n+westTime k) i=frame pulse (time n+westTime k) i := by
  rw [(h.clean p (by unfold horizon at room;omega) i lo (by omega : i<westRay k+25)).1,
    p.solo _ _ lo,(pulse.west k).early _ hi]

/-- Read all 25 physical cells along the west path. The row order is
both defects, marker only, pulse only. -/
theorem Flight.echo (h : Flight x n) (p : Wait n w) (room : horizon k≤w)
    (i : Nat) (hi : i<25) :
    let u := time n+westTime k
    let j := site n k+i
    run (drive x) u j=bit (95+i) ∧ run x u j=bit (95+i) ∧
    run pulse u j=(20123965:Nat).testBit i := by
  have lo : edge w≤westRay k+i := by unfold edge westRay;unfold horizon at room;omega
  obtain ⟨joined,solo⟩ := h.clean p (by unfold horizon at room;omega) _ lo
    (by omega : westRay k+↑i<westRay k+25)
  have bare := (p.solo (westTime k) _ lo).trans ((pulse.west k).2.1.1 i hi)
  have align : stock (westTime k) (westRay k+i)=bit (95+i) := by
    unfold stock
    exact bit.same (by unfold westTime westRay;omega)
  have eq : westRay k+↑i+↑(time n+westTime k:Nat)=site n k+↑i := by
    unfold westRay westTime site;omega
  rw [frame,eq,align] at joined solo
  rw [frame,eq] at bare
  exact ⟨joined,solo,bare⟩

/-- Two complementary readouts, separated by three
sites at one physical time. -/
theorem Flight.read (h : Flight x n) (p : Wait n w) (room : horizon k≤w) :
    let u := time n+westTime k
    let j := ↑(time n)-72-6*(k:Int)
    run (drive x) u j=false ∧ run x u j=false ∧ run pulse u j=true ∧
    run (drive x) u (j+3)=true ∧ run x u (j+3)=true ∧ run pulse u (j+3)=false := by
  obtain ⟨a,b,c⟩ := h.echo p room 3 (by decide)
  obtain ⟨d,e,f⟩ := h.echo p room 6 (by decide)
  rw [show site n k+↑(3:Nat)=↑(time n)-72-6*(k:Int) by unfold site;omega] at a b c
  rw [show site n k+↑(6:Nat)=↑(time n)-72-6*(k:Int)+3 by unfold site;omega] at d e f
  exact ⟨a,b,c,d,e,f⟩

/-- A single fixed XOR pulse and one distant stock bit. The response
length and any additional multiple of the initial separation are
arbitrary. -/
theorem reflection (K m : Nat) :
    let n := spacing K*(m+1)
    let x := target n
    (∀ u≤time n, ∀ i, (frame (drive x) u i ^^ frame x u i)=(frame pulse u i ^^ stock u i)) ∧
    ∀ k≤K, ∀ i<25,
      let u := time n+westTime k
      let j := site n k+(i:Nat)
      run (drive x) u j=bit (95+i) ∧ run x u j=bit (95+i) ∧
      run pulse u j=(20123965:Nat).testBit i := by
  let n := spacing K*(m+1)
  have p : Wait n (horizon K) := ⟨m+1,rfl⟩
  exact ⟨(target.flight n).silent,fun _ le => (target.flight n).echo p (by unfold horizon;omega)⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Stride.Echo
