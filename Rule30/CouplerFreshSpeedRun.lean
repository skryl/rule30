import Rule30.CouplerFreshSpeed
import Rule30.CouplerFreshLine

/-! Each delay returns a complete western program plus two live bits. -/
namespace Rule30.Coupler.Fresh.Speed
open Center.Reverse (word)
open MovingReel.March
open ForwardLoom.Braid (view view_run)
open Echo (Has West Segment Runs route)
open Duo (live)
open Triple (passes)
set_option maxRecDepth 12000
set_option maxHeartbeats 2300000
set_option Elab.async false

variable {x y z p q : Row} {i j : Int} {m n k r s t u : Nat} {a b c d e f v : Bool}
variable {h : Hop} {cs ds : List Hop}

def ticks (h : Hop) := 26*(order h).prior+(order h).scan.ticks+26*(order h).post
def offset (h : Hop) := 13*(order h).prior+(order h).scan.count+13*(order h).post-(order h).scan.ticks
def orderIn (h : Hop) (p : Row) :=
  route (passes (order h).prior) (Ray.line (order h).scan (route (passes (order h).post) p))

theorem shiftAt (z : Row) (l r : Nat) (s : Ray.Scan)
    (o : s.ticks≤13*l+s.count+13*r) :
    station (Ray.after (station z l) s) r=
      aim z (26*l+s.ticks+26*r) (13*l+s.count+13*r-s.ticks) := by
  funext i
  rw [station,Ray.after,station,view_run,view_run,view_run,
    aim,view,view,view,view,←run_add,←run_add,Nat.add_assoc]
  congr 1
  unfold position
  omega

theorem one (w : West z (orderIn h p)) (g : Has z (live a b)) :
    let y := aim z (ticks h) (offset h)
    West y p ∧ Has y (live (left h a b) (right h a b)) := by
  have j := checked h a b
  simp only [valid,Bool.and_eq_true] at j
  have f := Echo.sound j.1.1.1.1 w g
  have e := Ray.cross j.1.1.1.2 f.1 f.2
  have r := Echo.sound j.1.1.2 e.1 e.2
  rw [passes,passes,List.length_replicate,List.length_replicate] at r
  have o : (order h).scan.ticks≤13*(order h).prior+(order h).scan.count+13*(order h).post := by
    cases h <;> decide +kernel
  have m : station (Ray.after (station z (order h).prior) (order h).scan) (order h).post=
        aim z (ticks h) (offset h) := shiftAt z (order h).prior (order h).post (order h).scan o
  rw [m] at r
  refine ⟨r.1,?_⟩
  have d := r.2
  unfold Has at d
  change word (aim z (ticks h) (offset h)) 0 24=_
  rw [←cropped _ _ _ (table h a b).done.width (of_decide_eq_true j.1.2),d]
  exact eq_of_beq j.2

def tape : List Hop → Row → Row
  | [],p => p
  | h::cs,p => orderIn h (tape cs p)

def time : List Hop → Nat
  | [] => 0
  | h::cs => ticks h+time cs

def distance : List Hop → Nat
  | [] => 0
  | h::cs => offset h+distance cs

def output : List Hop → Bool → Bool → Bool × Bool
  | [],a,b => (a,b)
  | h::cs,a,b => output cs (left h a b) (right h a b)

theorem chain (w : West z (tape cs p)) (g : Has z (live a b)) :
    let y := aim z (time cs) (distance cs)
    West y p ∧ Has y (live (output cs a b).1 (output cs a b).2) := by
  induction cs generalizing z a b with
  | nil =>
    rw [time,distance,show aim z 0 0=z by funext j;simp [aim,view,run]]
    exact ⟨w,g⟩
  | cons h cs ih =>
    rw [tape] at w
    have f := one w g
    rw [time,distance,output,Fresh.later]
    exact ih f.1 f.2

def Returns (n : Nat) (cs : List Hop) :=
  time cs=39*n ∧ distance cs=18*n ∧ ∀a b:Bool, output cs a b=(a,b)

theorem Returns.execute (r : Returns n cs) (w : West z (tape cs p)) (g : Has z (live a b)) :
    West (aim z (39*n) (18*n)) p ∧ Has (aim z (39*n) (18*n)) (live a b) := by
  have q := chain w g
  rw [r.1,r.2.1,r.2.2] at q
  exact q

theorem glue (cs ds : List Hop) :
    time (cs++ds)=time cs+time ds ∧ distance (cs++ds)=distance cs+distance ds ∧
      ∀a b,output (cs++ds) a b=output ds (output cs a b).1 (output cs a b).2 := by
  induction cs with
  | nil => simp [time,distance,output]
  | cons h cs ih =>
    simp only [List.cons_append,time,distance,output,ih.1,ih.2.1,ih.2.2,Nat.add_assoc]
    simp

theorem Returns.add (a : Returns n cs) (b : Returns m ds) : Returns (n+m) (cs++ds) := by
  have g := glue cs ds
  refine ⟨by rw [g.1,a.1,b.1,Nat.mul_add],by rw [g.2.1,a.2.1,b.2.1,Nat.mul_add],?_⟩
  intro x y
  rw [g.2.2,a.2.2]
  exact b.2.2 x y

end Rule30.Coupler.Fresh.Speed
