import Rule30.TwoRenewalEdit

/-!
An intervention 26 ticks before a possible hit. The edit is on
the X literal, before the Y command and before the detector window
for that renewal. The edited orbit contains the actual pending Y
bit of the old row and the entire untouched tail.
-/
namespace Rule30.Two.Renewal
open Feedback.Five (Device State)
open Feedback.Five.Dwell (profile)
open Feedback.Five.Latch
open Feedback.Five.Latch.Once (pulse)
open Recurrent (frame toggle)

theorem beforeX (f g : Signal) {i n : Nat} (l : n≤i) :
    script (edit f i) g n=script f g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [script,script,ih (by omega),edit,if_neg (by omega)]

theorem forkX (f g : Signal) {i n : Nat} (l : i<n) :
    ∃ u, script f g n=script f g i++Test.mk false (f i)::u ∧
      script (edit f i) g n=script f g i++Test.mk false (!f i)::u := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases b : i=n
    · subst n
      refine ⟨[Test.mk true (g i)],?_⟩
      simp [script,beforeX f g (Nat.le_refl i),pair,edit]
    obtain ⟨u,a,d⟩ := ih (by omega)
    refine ⟨u++pair (f n) (g n),?_⟩
    rw [script,script,a,d,show edit f i n=f n by rw [edit,if_neg (by omega)]]
    simp [List.append_assoc]

def point (i : Nat) : Int := -24*(i:Int)-1
def initialChange (f g : Signal) (n i : Nat) := toggle (run (seed f g n) (52*i)) (point i)
def changedFrame (f g : Signal) (n i : Nat) := toggle (frame (seed f g n) (4*i)) (-1)

def observed (x : Row) (i t : Nat) :=
  Packet.Has (run x t) (Marker.site (52*i+t)) 12 2857

theorem single (f g : Signal) (n i : Nat) (j : Int) :
    initialChange f g n i j≠run (seed f g n) (52*i) j ↔ j=point i :=
  Recurrent.toggle_one _ _ _

theorem branch (f g : Signal) {n i : Nat} (l : i<n) (t : Nat) :
    observed (initialChange f g n i) i t ↔
      ∃ j, j<n ∧ 52*i+t=onset j ∧ First (edit f i) g j := by
  obtain ⟨u,e,d⟩ := forkX f g l
  have a := live f g n
  have b := live (edit f i) g n
  rw [machine,e] at a
  rw [machine,d] at b
  have z := same_pulses (reverse (execute a)).2 (execute b) t
  rw [length,show 2*(2*i)=4*i by omega,pulse,←Marker.Kind.first.advance,
    show 13*(4*i)=52*i by omega] at z
  have p := bounded (edit f i) g n (52*i+t)
  rw [exact_row,pulse] at p
  have r : toggle (frame (seed f g n) (4*i)) (-1)=
      fun j => initialChange f g n i (j-24*(i:Int)) := by
    funext j
    rw [toggle,initialChange,toggle,frame,point,show 13*(4*i)=52*i by omega,
      show 6*↑(4*i:Nat)=24*(i:Int) by omega]
    split <;> split <;> first | rfl | omega
  have c : observed (initialChange f g n i) i t ↔
      Marker.Kind.first.seen (toggle (frame (seed f g n) (4*i)) (-1)) t := by
    rw [observed,r,Marker.Kind.seen]
    simp only [Packet.Has,Recurrent.translate,Marker.site,Marker.Kind.width,Marker.Kind.word,if_true]
    have w (j : Nat) :
        -4-↑(6*t/13)+(j:Int)-24*i= -4-↑(6*(52*i+t)/13)+(j:Int) := by omega
    simp only [w]
  exact c.trans (z.trans p)

theorem absent {f g : Signal} {i : Nat} (h : First f g i) (n : Nat) :
    Joint (edit f i) g n ↔ Joint f g n ∧ n≠i := by
  by_cases b : n=i
  · subst n
    simp [Joint,edit,h.1.1]
  simp [Joint,edit,b]

end Rule30.Two.Renewal
