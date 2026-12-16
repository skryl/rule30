import Rule30.CouplerBadgeWord

/-! At every age, the finite edge band admits one of a bounded
set of representatives. A single stationary column at the
moving edge recovers the phase class. -/
namespace Rule30.Coupler.Badge
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Ruler (frame)
open QueueVeto.Stride (density oddPart)
set_option maxHeartbeats 340000
set_option maxRecDepth 5200
set_option Elab.async false
open Queue.Flare.Mill (slide slideRun)
open Chorus (Wake)

def At (x : Row) (d : Int) (u : Word) (t : Nat) :=
  same (slide x d) (frame (top (tag u)) t) (tag u).length

theorem shifted (x : Row) (d : Int) (t : Nat) :
    slide (run x t) (d+↑t)=frame (slide x d) t := by
  funext i
  rw [slide,frame,slideRun,slide,show i+(d+↑t)=i+↑t+d by omega]

variable {x y : Row} {u w : Word} {a b : Int} {t v : Nat}

theorem later (h : At x a u t) (r : Nat) : At (run x r) (a+↑r) u (t+r) := by
  rw [At,shifted,Ruler.add]
  exact same.next h _

theorem edge (h : At x a u t) : x a=true ∧ ∀i>a,x i=false := by
  have q := Pulse.dark (pale (tag u)) t
  constructor
  · rw [←Int.zero_add a]
    exact (h 0 (by omega)).trans (q.1.trans (high _))
  intro i l
  have r := (h (i-a) (by omega)).trans (q.2 _ (by omega))
  rw [slide,Int.sub_add_cancel] at r
  exact r

theorem wake (h : At x a u t) (n : Nat) : Wake x (a+↑n) n := by
  refine ⟨(edge (later h n)).1,?_⟩
  intro j e
  exact (edge (later h j)).2 _ (by omega)

theorem phase (s : Word) (t : Nat) :
    same (frame (top s) t) (frame (top s) (t%2^s.length)) s.length := by
  have m : ∀j,(crest s).row j=frame (top s) j := by
    intro j
    rw [Clock.row,show (crest s).P=1 from rfl,Nat.one_mul]
    rfl
  intro i p
  have l := deeper s s.length
  have g := (crest s).periodic (t%2^s.length) s.length (t/2^s.length) i (by omega)
  rw [Nat.mod_add_div,m,m] at g
  exact g

theorem copy (h : At x a u t) (i : Nat) (l : i≤(tag u).length) :
    run x i a=run (frame (top (tag u)) (t%2^(tag u).length)) i 0 := by
  have z : run x i a=run (slide x a) i 0 := by rw [slideRun,slide,Int.zero_add]
  rw [z]
  apply light_cone
  intro j p _
  exact (h j (by omega)).trans (phase (tag u) t j (by omega))

theorem suffix {m : Nat} (p : ∀i>0,x i=false) (q : ∀i>0,y i=false)
    (e : ∀i≤m,run x i 0=run y i 0) : same x y m := by
  have b (i : Int) (l : 0<i) : x i=y i := (p i l).trans (q i l).symm
  intro i l
  apply Classical.byContradiction
  intro n
  obtain ⟨k,r,d⟩ := exists_rightmost (fun f => n (congrFun f i)) b
  have a : i≤k := Int.le_of_not_gt (fun g => n (d _ g))
  have h : k≤0 := Int.le_of_not_gt (fun g => r (b k g))
  have w := (Rightmost.after ⟨r,d⟩ (-k).toNat).1
  rw [show k+↑(-k).toNat=0 by omega] at w
  exact w (e _ (by omega))

end Rule30.Coupler.Badge
