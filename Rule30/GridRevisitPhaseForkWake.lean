import Rule30.GridRevisitPhaseForkWakeCheck

/-!
An ordinary low pulse carries a generated bit thirty-three rays behind
its front. The standard twenty low cells and thirteen further cells
are the same in both cases. A single-cell change outside the standard
word alters the onward state. The proof uses only a finite strip of the
wake, with no restrictions farther east.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Fork.Wake
open HiddenFollow.Phase HiddenTile
open Fir (view)
open Ruler (frame)
open Relay (put)
open Fetch (Idle Signal)

def Plate (x : Row) (j : Int) (p : Nat) (b : Bool) :=
  Strip x (j-↑(width b)) (width b) (slab b p)
def Live (x : Row) (j : Int) (d : Bool) :=
  Strip x j (room d) (head d) ∧ Plate x j 18 true
def Block (x : Row) (j : Int) (p : Nat) :=
  Plate x j p false ∧ Plate x (j-3261) (p+10) true

set_option maxRecDepth 8192
set_option maxHeartbeats 11000000
set_option exponentiation.threshold 4000

theorem cycle (b : Bool) : ∀ p : Fin 34,
    slab b p.val<2^width b ∧ eff (slab b p.val)=pair (p.val+shift b) ∧
    ∀ q : Fin 4, eff q.val=pair p.val →
      tick (2^width b*q.val+slab b p.val)%2^width b=slab b (p.val+1) := by
  cases b <;> decide +kernel

theorem parts (b : Bool) (p : Nat) :
    slab b p<2^width b ∧ eff (slab b p)=pair (p+shift b) ∧
    ∀ q : Fin 4, eff q.val=pair p →
      tick (2^width b*q.val+slab b p)%2^width b=slab b (p+1) := by
  have h := cycle b ⟨p%34,by omega⟩
  dsimp only [slab,pair] at h ⊢
  rwa [Nat.mod_mod,show (p%34+shift b)%34=(p+shift b)%34 by omega,
    show (p%34+1)%34=(p+1)%34 by omega] at h

variable {x y : Row} {j : Int} {p q t : Nat} {b d : Bool}

theorem Plate.rephase (h : Plate x j p b) (l : p%34=q%34) : Plate x j q b := by
  rw [Plate,slab,←l]
  exact h

theorem Plate.congr (h : Plate x j p b) (l : ∀i<j,x i=y i) : Plate y j p b := by
  intro i e
  rw [←l _ (by omega)]
  exact h i e

theorem Plate.wait (h : Plate x j p b) (a : Idle x j p t) :
    Plate (frame x t) j (p+t) b := by
  induction t with
  | zero => rw [Ruler.origin];exact h
  | succ t ih =>
    obtain ⟨v,f,e⟩ := (a t (by omega)).small
    have z := Pace.join (l:=width b) (ih (fun i l => a i (by omega))) f (parts b (p+t)).1
    exact z.next.trim (by omega) ((parts b (p+t)).2.2 v e)

theorem Plate.quiet (h : Plate x j p b) (a : Idle x j p t) :
    Idle x (j-↑(width b)) (p+shift b) t := by
  intro i l
  have w : 2≤width b := by cases b <;> decide
  have z := h.wait (t:=i) (fun k e => a k (by omega))
  rw [show p+shift b+i=p+i+shift b by omega]
  exact ⟨_,fun k m => z k (by omega),(parts b (p+i)).2.1⟩

theorem Live.raw (h : Live x j d) : x (j+33)=d :=
  (h.1 33 (entrance d).1).trans (entrance d).2.1

theorem Live.common (h : Live x j d) : Strip x j 33 0x1e92b8c32 :=
  h.1.trim (Nat.le_of_lt (entrance d).1) (entrance d).2.2.1

theorem Live.low (h : Live x j d) : State.low.On x j :=
  h.common.trim (by decide) (by decide)

theorem Live.write (h : Live x j d) (u : Bool) :
    Signal (put x (j+33) u) (j-1850) 39 1407 u := by
  have g : Plate (put x (j+33) u) j 18 true :=
    h.2.congr (by intro i l;rw [put,if_neg (by omega)])
  have f : Packet.Has (view (put x (j+33) u) (j-1850)) 0 (1850+room d) (push d u) := by
    have z := Pace.join (l:=1850) g (Cascade.edit h.1 33 u) (parts true 18).1
    intro i l
    rw [view,Int.zero_add]
    exact (z i l).symm
  obtain ⟨v,w⟩ := (Seven.begin f).advance (exit d u).2
  rw [Tap.plane] at v
  refine ⟨?_,?_,by cases u <;> decide⟩
  · intro i l
    refine ⟨Packet.evolve (push d u) i,?_,cleared (exit d u).1 l⟩
    intro k e
    have z := w i l k e
    rw [Tap.plane] at z
    exact z
  intro i l
  have z := v i l
  rw [Int.zero_add] at z
  exact z.symm

theorem Live.send (h : Live x j d) : Signal x (j-1850) 39 1407 d := by
  have e : put x (j+33) d=x := by
    funext i
    rw [put]
    split
    · subst i;exact h.raw.symm
    rfl
  have v := h.write d
  rwa [e] at v

theorem Plate.hide (h : Plate x j p false) (a : Signal x j p t d) :
    Strip (frame x (t+2438)) (j-3261) (room d) (head d) ∧
    Idle x (j-3261) (p+10) (t+2438) := by
  have g := (h.wait a.1).rephase (q:=(out d).phase)
    (by have := a.2.2;omega)
  have f : Packet.Has (view (frame x (t+lag d)) (j-3261)) 0
      (3261+(out d).width) (seed d) := by
    have z := Pace.join (l:=3261) g a.2.1 (parts false (out d).phase).1
    intro i l
    rw [view,Int.zero_add]
    exact (z i l).symm
  have v := (entrance d).2.2.2
  obtain ⟨y,w⟩ := (Seven.begin f).advance v.2
  have m : lag d≤2438 := by cases d <;> decide
  rw [Tap.plane,←Ruler.add,show t+lag d+(2438-lag d)=t+2438 by omega] at y
  constructor
  · intro i l
    have z := y i l
    rw [Int.zero_add] at z
    exact z.symm
  intro i l
  by_cases e : i<t+lag d
  · exact h.quiet a.1 i e
  refine ⟨Packet.evolve (seed d) (i-(t+lag d)),?_,?_⟩
  · intro k g'
    have z := w (i-(t+lag d)) (by omega) k g'
    rw [Tap.plane,←Ruler.add,Nat.add_sub_of_le (by omega)] at z
    exact z
  have z := a.2.2
  rw [cleared (t:=i-(t+lag d)) v.1 (by omega),pair,pair,
    show ((out d).phase+10+(i-(t+lag d)))%34=(p+10+i)%34 by omega]

theorem Block.enter (h : Block x j p) (a : Signal x j p t d) :
    Live (frame x (t+2438)) (j-3261) d ∧
    Signal x (j-3261) (p+10) (t+2438) true := by
  obtain ⟨w,v⟩ := h.1.hide a
  have e : (p+10+(t+2438))%34=18 := by have := a.phase;omega
  have y : Live (frame x (t+2438)) (j-3261) d :=
    ⟨w,(h.2.wait v).rephase (by omega)⟩
  exact ⟨y,v,y.low,e⟩

theorem Block.pass (h : Block x j p) (a : Signal x j p t d) :
    Signal x (j-5111) (p+31) (t+3845) d := by
  obtain ⟨z,u⟩ := h.enter a
  have s := h.2.quiet (t:=t+2438) u.1
  have v := Fetch.Signal.prepend s z.send (by have := a.phase;change (p+10+21+_)%34=_;omega)
  rwa [show j-3261-↑(width true)=j-5111 by unfold width;simp;omega,show p+10+shift true=p+31 by rfl,
    show t+2438+1407=t+3845 by rfl] at v

end Rule30.Grid.Revisit.PhaseCounter.Fork.Wake
