import Rule30.TrackSpoolQuotientDelayPaceTripleRoute
import Rule30.TrackSpoolQuotientDelaySelect

/-!
The second and third departures are first hits of fixed local
tests relative to a previous departure. After the third mark has
been generated, changing only that one cell changes the next hit
time by two ticks. The fourth head is correct on both branches.
-/
namespace Rule30.TrackSpool.Quotient.Delay.Pace.Triple
open HiddenTile (Strip)
open HiddenTile.Relay (put)
open HiddenTile.Cascade (change)
open Ruler (frame)
set_option maxHeartbeats 4000000

def pause (d : Bool) := (!d).toNat
def span (g : Bool) := 2*g.toNat
def arm (d : Bool) := pause d+2

def accept (a b c : Bool) :=
  if c then a==b else !a && b

def second (x : Row) (j : Int) := !x (j+4) || x (j+12)
def third (x y : Row) (j : Int) := accept (y (j+1)) (y (j+2)) (x (j+3))

def First (p : Nat → Bool) (s : Nat) :=
  p s=true ∧ ∀i,i<s → p i=false

def Two (x : Row) (j : Int) (d : Bool) :=
  First (fun i => second (frame x i) j) (pause d)

def Three (x : Row) (j : Int) (g f : Bool) :=
  First (fun i => third (frame x i) (frame x (i+4)) j) (span g) ∧
    frame x (span g+4) j=f

def late (w : Nat) (i : Nat) :=
  accept ((Select.advance w (i+4)).testBit 1) ((Select.advance w (i+4)).testBit 2)
    ((Select.advance w i).testBit 3)

theorem table : ∀b d e f : Bool,
    let w := window b d e f
    w.testBit 4=(!d) ∧ w.testBit 12=false ∧ (Select.advance w 1).testBit 12=true ∧
    (Select.advance w (pause d+1)).testBit 1=e ∧
    (Select.advance w (arm d)).testBit 1=(!e) ∧
    ∀g : Bool,
      let z := change (Select.advance w (arm d)) 1 (!g)
      (Select.advance z (span g+4)).testBit 0=f ∧
      ∀i : Fin 3,i.val≤span g → late z i.val=decide (i.val=span g) := by
  decide +kernel

variable {x : Row} {j : Int} {b d e f : Bool}

theorem First.unique {p : Nat → Bool} {t u : Nat} (h : First p t) (l : First p u) :
    t=u := by
  have a : ¬t<u := fun r => Bool.false_ne_true ((l.2 t r).symm.trans h.1)
  have c : ¬u<t := fun r => Bool.false_ne_true ((h.2 u r).symm.trans l.1)
  omega

theorem firstEdit (h : Strip x j 21 (window b d e f)) (g : Bool) :
    Two (put x (j+4) (!g)) j g := by
  obtain ⟨_,a,u,_⟩ := table b d e f
  let y := put x (j+4) (!g)
  have c : second y j=g := by
    have r := (h 12 (by decide)).trans a
    change x (j+12)=false at r
    simp [second,y,put,show j+12≠j+4 by omega,r]
  have k := HiddenTile.Cascade.edit h 4 (!g)
  change Strip y j 21 _ at k
  have z := (Select.steps k 1) 12 (by decide)
  have l : ∀a : Bool,
      (Select.advance (change (window b d e f) 4 (!a)) 1).testBit 12=true :=
    (by decide : ∀b d e f a : Bool,
      (Select.advance (change (window b d e f) 4 (!a)) 1).testBit 12=true) b d e f
  have s : frame y 1 (j+12)=true := z.trans (l g)
  have i : second (frame y 1) j=true := by simp [second,s]
  change First (fun r => second (frame y r) j) (pause g)
  unfold First
  cases g
  · exact ⟨i,fun r l => by change second (frame y r) j=false;rw [show r=0 by change r<1 at l;omega,Ruler.origin];exact c⟩
  exact ⟨by change second (frame y 0) j=true;rw [Ruler.origin];exact c,
    fun r l => by change r<0 at l;omega⟩

theorem early (h : Strip x j 21 (window b d e f)) :
    x (j+4)=(!d) ∧ Two x j d ∧ frame x (pause d+1) (j+1)=e ∧
      frame x (arm d) (j+1)=(!e) := by
  obtain ⟨a,_,_,l,u,_⟩ := table b d e f
  have k : x (j+4)=(!d) := (h 4 (by decide)).trans a
  have r : put x (j+4) (!d)=x := by
    funext i
    rw [put]
    split
    · subst i;exact k.symm
    rfl
  have v := firstEdit h d
  rw [r] at v
  have m : pause d≤1 := by cases d <;> decide
  exact ⟨k,v,((Select.steps h (pause d+1)) 1 (by omega)).trans l,
    ((Select.steps h (arm d)) 1 (by unfold arm;omega)).trans u⟩

theorem lastEdit (h : Strip x j 21 (window b d e f)) (g : Bool) :
    Three (put (frame x (arm d)) (j+1) (!g)) j g f := by
  obtain ⟨a,l⟩ := (table b d e f).2.2.2.2.2 g
  let z := put (frame x (arm d)) (j+1) (!g)
  let w := change (Select.advance (window b d e f) (arm d)) 1 (!g)
  have v : Strip z j (21-2*arm d) w := HiddenTile.Cascade.edit (Select.steps h (arm d)) 1 (!g)
  have m : arm d≤3 := by cases d <;> decide
  have n : span g≤2 := by cases g <;> decide
  have r (i : Nat) (u : i≤span g) :
      third (frame z i) (frame z (i+4)) j=decide (i=span g) := by
    have s := Select.steps v (i+4)
    have t := Select.steps v i
    have c : frame z (i+4) (j+1)=(Select.advance w (i+4)).testBit 1 := s 1 (by omega)
    have p : frame z (i+4) (j+2)=(Select.advance w (i+4)).testBit 2 := s 2 (by omega)
    have u1 : frame z i (j+3)=(Select.advance w i).testBit 3 := t 3 (by omega)
    rw [third,c,p,u1]
    exact l ⟨i,by omega⟩ u
  refine ⟨⟨(r _ (Nat.le_refl _)).trans (decide_eq_true rfl),?_⟩,?_⟩
  · intro i l
    exact (r i (by omega)).trans (decide_eq_false (by omega))
  simpa using ((Select.steps v (span g+4)) 0 (by omega)).trans a

theorem normal (h : Strip x j 21 (window b d e f)) :
    Three (frame x (arm d)) j e f := by
  have a := (early h).2.2.2
  have r : put (frame x (arm d)) (j+1) (!e)=frame x (arm d) := by
    funext i
    rw [put]
    split
    · subst i;exact a.symm
    rfl
  have g := lastEdit h e
  rwa [r] at g

end Rule30.TrackSpool.Quotient.Delay.Pace.Triple
