import Rule30.QueueDialDuskSearch

/-! Current and new slots are counted only modulo three. A physical mask sample suffices to transport all unconsumed data and encode the selected write. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Dusk
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
local notation "flow" => HiddenTile.Ivy.Fifo.line
set_option maxRecDepth 5200
set_option maxHeartbeats 240000
set_option Elab.async false
open Gong (release)
open DoubleRelay.Bobbin.Track hiding frame
local notation "B" => Penta.Path.begin
local notation "T" => Penta.Path.trace
open Glide (block delay doubled grows early late same next hop)
open Gauge (laps measured push grow)
def boot (z h₀ : Nat) (v : Word) (t h r : Nat) :=
  ∃u,Gauge.boot h₀ v u h r ∧ t=block z 1+u


def move (x : Nat → Bool) (t h r i j : Nat) (rule : Word) (t' h' r' j' : Nat) :=
  h≠r ∧ ∃k b u d,test x t h i k b ∧
    let m := marker x (next t k)
    let s := if b then rule else []
    laps h (10-2*(b ^^ part m i).toNat) u ∧
    push r (veil m j s) d r' ∧ t'=hop (next t k)+(u+d) ∧ h'=grow h ∧ j'=(j+s.length)%3

variable (p : CTS.Program) (w : Word) (n : Nat)

theorem setup (t h r : Nat) :
    boot (pad p w) (scale w) (veil (mask w) 0 w) t h r ↔
      t=stamp p w 0 ∧ h=front w 0 ∧ r=rear p w 0 := by
  have f (u : Nat) : Gauge.boot (scale w) (veil (mask w) 0 w) u h r ↔
      u=age p w 0 ∧ h=front w 0 ∧ r=rear p w 0 := by
    rw [scale,Gauge.loaded,length];rfl
  rw [boot,stamp,mark,entry]
  constructor
  · rintro ⟨u,g,z⟩
    have y := (f u).mp g
    rw [y.1] at z
    exact ⟨z,y.2⟩
  rintro ⟨a,l⟩
  exact ⟨_,(f _).mpr ⟨rfl,l⟩,a⟩

theorem transition :
    hop (next (stamp p w n) (skips w n))=mark p w n (entry w (n+1)) := by
  rw [arrived,carry _ _ _ _ (Nat.lt_of_lt_of_le (deep ..) (ahead ..)),entry]

theorem rises : rank w (n+1)=rank w n+3 := by unfold rank;omega

theorem larger : grow (front w n)=front w (n+1) := by
  rw [Gauge.growth,front,front,rises,Nat.pow_add _ _ 3]


def index := (n+(flow p w n).length)%3

theorem short (m : Bool) (n : Nat) : part m (n%3)=part m n := by simp only [part,Nat.mod_mod]

theorem slots (b : Bool) (v : Word) (y : flow p w n=b::v) :
    (index p w n+(if b then p.rules (Cursor.slot p n) else []).length)%3=index p w (n+1) := by
  rw [index,index,Cursor.position,y,List.length_cons,ForwardLoom.Spur.Walker.symbols p w n b v y,
    List.length_append,production]
  omega

theorem timing (b : Bool) (v : Word) (y : flow p w n=b::v) (d r : Nat) :
    push (rear p w n) (veil (mask w) (index p w n) (if b then p.rules (Cursor.slot p n) else [])) d r ↔
    age p w n+(front w n*(10-2*(b ^^ part (mask w) n).toNat)+d)=age p w (n+1) ∧ r=rear p w (n+1) := by
  let m := mask w
  let c := b ^^ part m n
  let u := veil m (n+1) v
  let s := production p (3*n) b
  have f : rear p w n=2^(rank w n+3+3*u.length) := by
    rw [rear,y,List.length_cons,show u.length=v.length from length m _ v]
    congr 1;omega
  have g : age p w n+front w n*(10-2*c.toNat)=release (rank w n+3) u := by
    rw [age,y];exact Gauge.gap _ _ _
  have e : flow p w (n+1)=v++s := ForwardLoom.Spur.Walker.symbols p w n b v y
  have k : veil m (n+1) (v++s)=u++veil m (index p w n) s := by
    rw [append,rotate m s _ (index p w n) (by rw [index,y,List.length_cons];omega)]
  rw [Cursor.position,f,←Nat.add_assoc,g,age,rear,e,rises]
  have a := Gauge.extended (rank w n+3) u (veil m (index p w n) s) d r
  rw [←k,length m (n+1) (v++s)] at a
  exact a

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Dusk
