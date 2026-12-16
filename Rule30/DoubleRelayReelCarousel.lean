import Rule30.DoubleRelayReelHandoff

/-!
A finite number of ordinary Carousel windows, then unbounded three-cell
feedback. The final Carousel answer occupies the right slot. No copies
of original inputs are queried once the short strip has begun.
-/
namespace Rule30.DoubleRelay.Reel.Handoff
open HiddenTile.Holly ForwardLoom.Carousel
open Recurrent (frame frame_add)
set_option Elab.async false

def trail (z v : Row) (d : Nat) (j : Int) : Nat → Row
  | 0 => load (source v d (j+1)) z
  | k+1 => load (stage v d j) (trail z v d (j+1) k)

def launch (z v : Row) (d : Nat) (j : Int) (k : Nat) :=
  pack (load (boot v d j) (trail z v d j k)) (bits false false false)
def board := launch (load gate ready)
def entering (v : Row) (d : Nat) (j : Int) (k : Nat) :=
  frame (board v d j k) (date d k)
def arrival (v : Row) (d : Nat) (j : Int) (k : Nat) :=
  hand (frame (board v d j k) (answer d k))
def time (d k : Nat) := 13*answer d k+327
def offset (d k : Nat) : Int := 6*↑(answer d k)+153
def rawState (v : Row) (d : Nat) (i : Int) : Three.State :=
  (layer v d i,layer v d (i+1),layer v (d+1) i)

variable {v u x : Row} {d k : Nat} {j : Int}

private theorem loaded (z v : Row) (d : Nat) (j : Int) (k : Nat) :
    Packet (frame (launch z v d j k) (ForwardLoom.Carousel.ready d)) (trail z v d j k)
      (bits (layer v d (j-1)) (layer v d j) false) := by
  have h := packed (load (boot v d j) (trail z v d j k)) (bits false false false)
  rw [boot,load.add,load.add,load.add] at h
  rw [launch,boot,load.add,load.add,load.add,ForwardLoom.Carousel.ready,
    frame_add,frame_add,frame_add]
  exact rolled (place (rolled (place h)))

private theorem advance {z : Row} (p : Packet x (trail z v d j k)
    (bits (layer v d (j-1)) (layer v d j) false)) :
    let i := j+↑k
    Packet (frame x (stride d*k+latency d)) z
      (bits (layer v d (i-1)) (layer v d i) (layer v d (i+1))) := by
  induction k generalizing j x with
  | zero =>
    rw [trail] at p
    simpa only [Nat.mul_zero,Nat.zero_add,Int.natCast_zero,Int.add_zero] using place p
  | succ k ih =>
    rw [trail,ForwardLoom.Carousel.stage,load.add,load.add] at p
    have q := reset (result (place p))
    rw [←frame_add,←frame_add,show latency d+1767+39=stride d by unfold stride;omega] at q
    have h : Packet (frame x (stride d)) (trail z v d (j+1) k)
        (bits (layer v d (j+1-1)) (layer v d (j+1)) false) := by
      rw [Int.add_sub_cancel]
      exact q
    have r := ih h
    dsimp only at r ⊢
    rw [←frame_add] at r
    rw [show stride d*(k+1)+latency d=stride d+(stride d*k+latency d) by
      rw [Nat.mul_succ];omega,show j+↑(k+1:Nat)=j+1+↑k by omega]
    exact r

theorem ingress (z v : Row) (d : Nat) (j : Int) (k : Nat) :
    let i := j+↑k
    Packet (frame (launch z v d j k) (date d k)) z
      (bits (layer v d (i-1)) (layer v d i) (layer v d (i+1))) := by
  have p := advance (loaded z v d j k)
  dsimp only at p
  rw [←frame_add,←Nat.add_assoc] at p
  exact p

theorem reached (v : Row) (d : Nat) (j : Int) (k : Nat) :
    let i := j+↑k
    Packet (entering v d j k) (load gate ready)
      (bits (layer v d (i-1)) (layer v d i) (layer v d (i+1))) :=
  ingress _ _ _ _ _

theorem joined (v : Row) (d : Nat) (j : Int) (k : Nat) :
    Three.Live (arrival v d j k) (rawState v d (j+↑k)) := by
  rw [arrival,answer,frame_add]
  exact connect (reached _ _ _ _)

/-- Physical pins of the final Carousel gate before adaptation. -/
theorem exit (v : Row) (d : Nat) (j : Int) (k : Nat) :
    let y := frame (board v d j k) (answer d k)
    (y 4,y 6,y 7)=rawState v d (j+↑k) := by
  have r := taps (result (reached v d j k))
  rw [entering,←frame_add] at r
  dsimp only
  rw [answer,r.1,r.2.1,r.2.2]
  rfl

theorem coordinates (v : Row) (d : Nat) (j : Int) (k : Nat) (i : Int) :
    arrival v d j k i=run (board v d j k) (time d k) (i-offset d k) := by
  rw [arrival,raw,time,run_add,offset]
  unfold frame
  rw [Recurrent.translate]
  congr 1
  omega

theorem readAt (v : Row) (d : Nat) (j : Int) (k n : Nat) (i : Int) :
    Three.frame (arrival v d j k) n i =
      run (board v d j k) (time d k+6*n) (i-offset d k-4*(n:Int)) := by
  have a : arrival v d j k=fun i => run (board v d j k) (time d k) (i-offset d k) :=
    funext (coordinates v d j k)
  rw [Three.frame,visit,a,Recurrent.translate,run_add]
  congr 1
  omega

/-- Every strip visit directly on the original Rule 30 orbit. -/
theorem sweep (v : Row) (d : Nat) (j : Int) (k n : Nat) :
    let y := run (board v d j k) (time d k+6*n)
    let a := offset d k+4*(n:Int)
    (y (8-a),y (9-a),y (10-a))=Three.states (rawState v d (j+↑k)) n := by
  have p := ((joined v d j k).again n).here.read
  rw [Three.read,readAt,readAt,readAt] at p
  simpa only [Int.sub_sub] using p

/-- Compare any triple substituted at the individual Carousel contacts.
The result still has a legal full strip for all later visits. -/
theorem trialRun (v : Row) (d : Nat) (j : Int) (k : Nat) (a b c : Bool) (n : Nat) :
    let i := j+↑k
    let y := hand (trial (entering v d j k) (layer v d i) (layer v d (i+1)) a b c)
    Three.read (Three.frame y n)=Three.states (output a b c) n :=
  edited (reached _ _ _ _) _ _ _ _

theorem unedited (v : Row) (d : Nat) (j : Int) (k : Nat) :
    let i := j+↑k
    hand (trial (entering v d j k) (layer v d i) (layer v d (i+1))
      (layer v d (i-1)) (layer v d i) (layer v d (i+1)))=arrival v d j k := by
  dsimp only
  rw [ordinary (reached v d j k),entering,←frame_add]
  rfl

private theorem trailOnly {z : Row} (g : ∀i,j+1-↑d≤i → i≤j+↑k+1+↑d → u i=v i) :
    trail z u d j k=trail z v d j k := by
  induction k generalizing j with
  | zero =>
    have p : source u d (j+1)=source v d (j+1) := depends (by intros;apply g <;> omega)
    rw [trail,trail,p]
  | succ k ih =>
    have p : source u d (j+1)=source v d (j+1) := depends (by intros;apply g <;> omega)
    rw [trail,trail,ForwardLoom.Carousel.stage,ForwardLoom.Carousel.stage,p,ih (j:=j+1) (by intros;apply g <;> omega)]

theorem inputOnly (z : Row) (g : ∀i,j-1-↑d≤i → i≤j+↑k+1+↑d → u i=v i) :
    launch z u d j k=launch z v d j k := by
  have l : source u d (j-1)=source v d (j-1) := depends (by intros;apply g <;> omega)
  have m : source u d j=source v d j := depends (by intros;apply g <;> omega)
  have r : trail z u d j k=trail z v d j k := trailOnly (by intros;apply g <;> omega)
  rw [launch,launch,boot,boot,l,m,r]

end Rule30.DoubleRelay.Reel.Handoff
