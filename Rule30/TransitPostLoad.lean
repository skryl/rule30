import Rule30.TransitPostCode
import Rule30.TransitWestWait

/-!
Load data by taking a finite phase of a single marker to the left
of an arbitrary source. At every later time the same sparse cells
still contain a reversible encoding of the entire input. Different
phases here correspond to different initial patches, all read at the
same time. The intervening cells are part of the phase encoding.
-/
namespace Rule30.Transit.Post
open Ruler (frame)
open Arithmetic (Tape Agree)
open Ruler.Tapped.Flow (Bits Digital)
open West.Wait (Message)

def marker (j : Int) := decide (j=14)
def delta (i j : Nat) := frame marker (2^i) (14-j) ^^ marker (14-j)
def ray (i : Nat) : Int := 14-↑(Odometer.first (delta i) (2*2^i))

theorem edge : Center.Edge marker 14 := ⟨by decide,fun j lt => by simp [marker,show j≠14 by omega]⟩

theorem high (t : Nat) : frame marker t 14=true :=
  West.Wait.high (by decide) (fun j lo _ => by simp [marker,show j≠14 by omega])

theorem empty (t : Nat) (j : Int) (hi : 14<j) : frame marker t j=false :=
  West.blank (b:=14) (fun i l => by simp [marker,show i≠14 by omega]) t _ hi

theorem active (i : Nat) : delta i (2*2^i)=true := by
  have pos := Nat.two_pow_pos i
  rw [delta,frame,show (14:Int)-↑(2*2^i:Nat)+↑(2^i:Nat)=14-↑(2^i:Nat) by omega,
    (edge.after _).1,edge.2 _ (by omega)]
  rfl

theorem rays : Front.Rays marker 1 ray := by
  intro i
  rw [Nat.one_mul]
  let p := Odometer.first (delta i) (2*2^i)
  obtain ⟨_,low,last⟩ := Odometer.first_spec (delta i) (2*2^i)
  have yes : delta i p=true := by
    cases h : delta i p with
    | true => rfl
    | false =>
      have e : p=2*2^i := last h
      exact False.elim (by rw [e,active] at h;contradiction)
  constructor
  · exact (show ∀ u v : Bool, (u ^^ v)=true → u≠v by decide) _ _ yes
  intro j hi
  by_cases right : 14<j
  · rw [empty _ _ right]
    simp [marker,show j≠14 by omega]
  change 14-(p:Int)<j at hi
  have e : delta i (14-j).toNat=false := low _ (by change (14-j).toNat<p;omega)
  rw [delta,show (14:Int)-↑(14-j).toNat=j by omega] at e
  exact (show ∀ u v : Bool, (u ^^ v)=false → u=v by decide) _ _ e

theorem base : ray 0=13 ∧ ray 1=11 ∧ ray 2=10 := by decide +kernel

theorem below (i : Nat) : ray i<14 := by
  have p := rays.upper i
  rw [base.1] at p
  omega

def load (x : Row) (k : Nat) : Row := fun j => if j<14 then frame marker k j else x j

def bank (x : Row) (t : Nat) : Bits := fun k i => frame (load x k) t (ray i)
def idle (t : Nat) : Bits := fun k i => frame marker (k+t) (ray i)

variable {x : Row} {t n : Nat} {b : Bool} {B : Int}

theorem load.left (x : Row) (k : Nat) (j : Int) (lo : j<14-2*k) : load x k j=false := by
  rw [load,if_pos (by omega),frame]
  exact (edge.after k).2 _ (by omega)

theorem load.right (blank : ∀ j>B, x j=false) (k : Nat) (j : Int) (hi : max B 14<j) :
    load x k j=false := by
  rw [load,if_neg (by omega),blank _ (by omega)]

theorem source (x : Row) (k t : Nat) (j : Int) (hi : 14≤j) :
    frame (load x k) t j=frame x t j :=
  Ruler.same (a:=14) (fun u l => by simp [load,show ¬u<14 by omega]) t j hi

theorem loaded (h : Message x n b) (k : Nat) : Message (load x k) n b := by
  have := h.delay
  exact ⟨h.delay,h.marker,fun j lo hi => by rw [load,if_neg (by omega),h.gap j lo hi],
    by rw [load,if_neg (by omega),h.bit],
    by rw [load,load,if_neg (by omega),if_neg (by omega),h.live]⟩

/-- The bit comparison is between two different initial words with the
same incoming source, at a common physical time t. -/
theorem digital (x : Row) (t : Nat) : Digital (bank x t) := by
  intro i k
  have e : Rightmost (frame marker (k+2^i)) (frame marker k) (ray i) := by
    simpa only [Nat.one_mul] using rays.shift i k
  have init : Rightmost (load x (k+2^i)) (load x k) (ray i) := by
    refine ⟨by simpa only [load,if_pos (below i)] using e.1,fun j hi => ?_⟩
    rw [load,load,e.2 _ hi]
  exact (show ∀ a b : Bool, a≠b → a= !b by decide) _ _ (Ruler.front init t).1

theorem idle.digital (t : Nat) : Digital (idle t) := by
  intro i k
  rw [idle,idle,show k+2^i+t=k+t+2^i by omega]
  simpa only [Nat.one_mul] using rays.flip i (k+t)

theorem waiting (m : Message x n b) (k t : Nat) (le : t≤n) (j : Int) (lo : j<14) :
    frame (load x k) t j=frame marker (k+t) j := by
  induction t generalizing j with
  | zero => rw [Ruler.origin,load,if_pos lo,Nat.add_zero]
  | succ t ih =>
    rw [← Nat.add_assoc,West.tick,West.tick,ih (by omega) _ lo]
    by_cases top : j=13
    · rw [top,show (13:Int)+1=14 by decide,source _ _ _ _ (by decide),m.before _ (by omega),high]
      simp [localRule]
    rw [ih (by omega) _ (by omega)]
    by_cases near : j=12
    · rw [near,show (12:Int)+2=14 by decide,source _ _ _ _ (by decide),m.before _ (by omega),high]
    rw [ih (by omega) _ (by omega)]

theorem aligned (h : Message x n b) : bank x n=idle n :=
  funext fun k => funext fun i => waiting h k _ (Nat.le_refl _) _ (below i)

/-- A single input encoder, independent of the payload and suffix.
All later readings are taken directly on the same fixed raw addresses. -/
def input (n : Nat) (w : Tape) (m : Nat) := decode (idle n) w m

theorem initial (h : Message x n b) (w : Tape) (m : Nat) :
    input n w m<2^m ∧ Agree m (bank x n (input n w m)) w := by
  rw [aligned h]
  exact ⟨Ruler.Tapped.Flow.small _ _ _,decode.reads (idle.digital n) _ _⟩

theorem recover (h : Message x n b) (w : Tape) (m t : Nat) :
    Agree m (convert (bank x t) (idle n) (bank x t (input n w m))) w := by
  rw [convert.spec (digital _ _) (idle.digital n),← aligned h]
  exact (initial h w m).2

theorem step (x : Row) (k t : Nat) :
    convert (bank x t) (bank x (t+1)) (bank x t k)=bank x (t+1) k :=
  convert.spec (digital _ _) (digital _ _) k

end Rule30.Transit.Post
