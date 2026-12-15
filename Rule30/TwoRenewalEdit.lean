import Rule30.TwoRenewalHead
import Rule30.RecurrentWrite

/-!
A one-cell intervention on the second zero wire. Every future
pulse agrees with changing that one occurrence in the input
signal. This includes the end of the finite prefix and the
entire silent continuation.
-/
namespace Rule30.Two.Renewal
open Feedback.Five (Device State packet Held)
open Feedback.Five.Dwell (profile)
open Feedback.Five.Latch
open Feedback.Five.Latch.Once (pulse)
open Recurrent (frame toggle)

def edit (g : Signal) (i : Nat) : Signal := fun j => if j=i then !g j else g j
def lead (f g : Signal) (i : Nat) := script f g i++[Test.mk false (f i)]
def onset (i : Nat) := 52*i+26
def wire (i : Nat) : Int := -24*(i:Int)-13

theorem same_before (f g : Signal) {i n : Nat} (l : n≤i) :
    script f (edit g i) n=script f g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [script,script,ih (by omega),edit,if_neg (by omega)]

theorem fork (f g : Signal) {i n : Nat} (l : i<n) :
    ∃ u, script f g n=lead f g i++Test.mk true (g i)::u ∧
      script f (edit g i) n=lead f g i++Test.mk true (!g i)::u := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases b : i=n
    · subst n
      refine ⟨[],?_⟩
      simp [script,same_before f g (Nat.le_refl i),lead,pair,edit,List.append_assoc]
    obtain ⟨u,a,d⟩ := ih (by omega)
    refine ⟨u++pair (f n) (g n),?_⟩
    rw [script,script,a,d,show edit g i n=g n by rw [edit,if_neg (by omega)]]
    simp [List.append_assoc]

theorem silent {x : Row} {s : State} (h : Held x profile s) (t : Nat) : ¬pulse x t := by
  have a : (Once.rest (t+1)).Live x profile s := by
    refine ⟨?_,h.data⟩
    rw [Once.rest_codes]
    exact h.base.trans (Feedback.Five.Dwell.rotations _).symm
  intro e
  apply Once.quiet a
  exact ⟨t,by rw [Device.cost,Once.rest_codes,List.length_replicate];omega,e⟩

theorem same_pulses {x y : Row} {s : State} {u : List Test}
    (a : (tape u).Live x profile s) (b : (tape u).Live y profile s) (t : Nat) :
    pulse x t ↔ pulse y t := by
  induction u generalizing x y s t with
  | nil => exact iff_of_false (silent a t) (silent b t)
  | cons c u ih =>
    by_cases l : t<26
    · rw [pulse,Marker.Kind.first.exact a.split.1 l,Marker.Kind.first.exact b.split.1 l]
    rw [show t=13*2+(t-26) by omega,pulse,Marker.Kind.first.advance,
      Marker.Kind.first.advance]
    exact ih (Feedback.Five.Latch.step a) (Feedback.Five.Latch.step b) _

def change (f g : Signal) (n i : Nat) := toggle (frame (seed f g n) (4*i+2)) (-1)

theorem future (f g : Signal) {n i : Nat} (l : i<n) (t : Nat) :
    pulse (change f g n i) t ↔ ∃ j, j<n ∧ onset i+t=onset j ∧ First f (edit g i) j := by
  obtain ⟨u,e,d⟩ := fork f g l
  have a := live f g n
  have b := live f (edit g i) n
  rw [machine,e] at a
  rw [machine,d] at b
  have k : 2*(lead f g i).length=4*i+2 := by rw [lead,List.length_append,length];simp;omega
  have z := same_pulses (reverse (execute a)).2 (execute b) t
  rw [k,pulse,←Marker.Kind.first.advance,show 13*(4*i+2)=onset i by rw [onset];omega] at z
  rw [change,pulse,z]
  have g := bounded f (edit g i) n (onset i+t)
  rw [exact_row] at g
  exact g

def altered (f g : Signal) (n i : Nat) := toggle (run (seed f g n) (onset i)) (wire i)

theorem one (f g : Signal) (n i : Nat) (j : Int) :
    altered f g n i j≠run (seed f g n) (onset i) j ↔ j=wire i :=
  Recurrent.toggle_one _ _ _

def seen (x : Row) (i t : Nat) :=
  Packet.Has (run x t) (Marker.site (onset i+t)) 12 2857

theorem physical (f g : Signal) {n i : Nat} (l : i<n) (t : Nat) :
    seen (altered f g n i) i t ↔ ∃ j, j<n ∧ onset i+t=onset j ∧ First f (edit g i) j := by
  have e : change f g n i=fun j => altered f g n i (j-6*(4*(i:Int)+2)) := by
    funext j
    rw [change,toggle,altered,toggle,frame,wire,onset,
      show 13*(4*i+2)=52*i+26 by omega,show (↑(4*i+2:Nat):Int)=4*i+2 by omega]
    split <;> split <;> first | rfl | omega
  rw [←future f g l,seen,e,pulse,Marker.Kind.seen]
  simp only [Packet.Has,Recurrent.translate,Marker.site,Marker.Kind.width,Marker.Kind.word,
    if_true,onset]
  have u (j : Nat) :
      -4-↑(6*t/13)+(j:Int)-6*(4*i+2)= -4-↑(6*(52*i+26+t)/13)+(j:Int) := by omega
  simp only [u]

end Rule30.Two.Renewal
