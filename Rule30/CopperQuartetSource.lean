import Rule30.CopperQuartetTable
import Rule30.CopperOctaveAge

/-! The 110 payload in the same eight-phase Latch. After h halving sweeps the two independently chosen input symbols survive at positions two and ten. -/
namespace Rule30.Copper.Quartet
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass
open Queue.Binary (age body parse elapsed Move)
open Queue.Fast (Clock shape)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Tower.Sentry.Canal hiding extra
open Pulse (Word)
open Ruler (frame)
open Track.Latch.Pair (payload)
open GuardFork (Socket)
open Chant (program)
open Track.Latch.Silence (front_pick selected_at)
open Track (Triple High)
open Track.Latch (Emitter)
set_option Elab.async false
set_option maxRecDepth 4096

def pattern : Word := [true,true,false]
def p := program pattern
def R (h : Nat) := 2^h
def tile (h : Nat) (a : Bool) := a::List.replicate (R h-1) false
def middle (h : Nat) :=
  tile h false ++ (tile h false ++ (tile h false ++
  (tile h false ++ (tile h false ++ (tile h false ++ tile h false)))))
def left (h : Nat) := tile h false ++ tile h false
def word (h : Nat) (x y : Bool) := left h ++ (tile h x ++ (middle h ++ tile h y))
def small (x y : Bool) : Word := [false,false,x,false,false,false,false,false,false,false,y]
def tape (h : Nat) (x y : Bool) := Weave.input (word h x y)
def root (h : Nat) (x y : Bool) := CTS.initial p (tape h x y)
def now (h : Nat) (x y : Bool) := state p (tape h x y)
def before (h : Nat) := 440*(R h-1)
def K (h n : Nat) := before h+1170+840*n
def r (h : Nat) := 16*R h+1
def s (h : Nat) := 80*R h+1

variable (h n : Nat) (x y : Bool)

theorem pos : 0<R h := Nat.two_pow_pos _

theorem size (a : Bool) : (tile h a).length=R h := by
  rw [tile,List.length_cons,List.length_replicate]
  have := pos h
  omega

theorem front : (left h).length=2*R h := by
  rw [left,List.length_append,size];omega

theorem center : (middle h).length=7*R h := by
  simp only [middle,List.length_append,size]
  omega

theorem length : (word h x y).length=2^h*11 := by
  simp only [word,List.length_append,front,size,center,R]
  omega

theorem selected : Track.pick (2^h) 0 (word h x y)=small x y := by
  have q : 0<2^h := pos h
  have a (u : Word) (b : Bool) :
      Track.pick (2^h) 0 (tile h b++u)=[b]++Track.pick (2^h) 0 u :=
    front_pick _ _ q (size h b) rfl
  have b (c : Bool) : Track.pick (2^h) 0 (tile h c)=[c] :=
    Track.Latch.Silence.tile_pick _ q (size h c) rfl
  simp only [word,left,middle,List.append_assoc,a,b]
  rfl

theorem preparation :
    (Track.Latch.machine pattern).state (false,word h x y) h=(false,small x y) ∧
    iterateSource CTS.next (root h x y) (before h)=Track.Latch.initial pattern (small x y) := by
  have t := selected_at pattern (word h x y) h 11 (length h x y)
  rw [selected,show 40*(2^h-1)*11=before h by unfold before R;omega] at t
  exact t

theorem liveAll (j : Nat) : live p (tape h x y) j := by
  have a : word h x y≠[] := List.length_pos_iff.mp (by
    rw [length]
    have := Nat.two_pow_pos h
    omega)
  exact fun i _ => Track.Latch.forever pattern (false,word h x y) a i

def grid : Grid where
  k := K h n
  r := r h
  s := s h
  lt := by unfold r s;have := pos h;omega
  room := by unfold s K before;have := pos h;omega

theorem xCost : age 0 (tape h true y)=age 0 (tape h false y)+(grid h n).u := by
  let v := List.replicate (R h-1) false++(middle h++tile h y)
  have a (b : Bool) : word h b y=left h++b::v := by
    rw [word,tile,List.cons_append]
  rw [tape,tape,a,a,Octave.difference,front,show 8*(2*R h)+1=r h by unfold r;omega]
  rfl

theorem yCost : age 0 (tape h x true)=age 0 (tape h x false)+(grid h n).v := by
  let u := left h++(tile h x++middle h)
  have a (b : Bool) : word h x b=u++b::List.replicate (R h-1) false := by
    simp only [word,tile,u,List.append_assoc]
  have l : u.length=10*R h := by
    rw [show u=left h++(tile h x++middle h) from rfl,List.length_append,front,
      List.length_append,size,center];omega
  rw [tape,tape,a,a,Octave.difference,l,show 8*(10*R h)+1=s h by unfold s;omega]
  rfl

theorem affine :
    age 0 (tape h x y)=age 0 (tape h false false)+(grid h n).diff x y := by
  cases x <;> cases y
  · simp [Grid.diff]
  · rw [yCost h n false];simp [Grid.diff]
  · rw [xCost h n false];simp [Grid.diff]
  rw [yCost h n true,xCost h n false]
  simp [Grid.diff,Nat.add_assoc]

end Rule30.Copper.Quartet
