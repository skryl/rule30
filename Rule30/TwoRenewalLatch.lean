import Rule30.TwoRenewalSource
import Rule30.TwoFiveLatchRotation
import Rule30.TwoFiveLatchStream

/-!
At each renewal exactly one literal is taken from each side.
The first joint success is a single 12-cell moving word. After
that success the packet retains the positive answer.
-/
namespace Rule30.Two.Renewal
open Feedback.Five (Device State packet Held)
open Feedback.Five.Latch
open Feedback.Five.Latch.Once (pulse)
open Recurrent (frame)

def pair (u v : Bool) : List Test := [⟨false,u⟩,⟨true,v⟩]
def script (f g : Signal) : Nat → List Test
  | 0 => []
  | n+1 => script f g n++pair (f n) (g n)

def won (f g : Signal) : Nat → Bool
  | 0 => false
  | n+1 => won f g n || (f n && g n)

def machine (f g : Signal) (n : Nat) := tape (script f g n)

theorem length (f g : Signal) (n : Nat) : (script f g n).length=2*n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [script,List.length_append,ih,Nat.mul_succ];rfl

theorem turns (f g : Signal) (n : Nat) : (machine f g n).cost=4*n := by
  rw [machine,cost,length];omega

theorem result (f g : Signal) (n : Nat) :
    (machine f g n).action 4=level (won f g n) true := by
  unfold machine
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [script,compose,ih,won,pair,tape,Device.apply_seq,gate,if_neg (by decide),
      tape,Device.apply_seq,gate,if_pos rfl,Bool.true_and]
    rfl

theorem won_iff (f g : Signal) (n : Nat) : won f g n=true ↔ ∃ i, i<n ∧ Joint f g i := by
  induction n with
  | zero => simp [won]
  | succ n ih =>
    rw [won,Bool.or_eq_true,ih,Bool.and_eq_true]
    constructor
    · rintro (⟨i,l,h⟩|h)
      · exact ⟨i,by omega,h⟩
      exact ⟨n,by omega,h⟩
    rintro ⟨i,l,h⟩
    by_cases e : i=n
    · exact .inr (e ▸ h)
    exact .inl ⟨i,by omega,h⟩

theorem first_iff (f g : Signal) (n : Nat) :
    First f g n ↔ won f g n=false ∧ f n=true ∧ g n=true := by
  rw [←Bool.not_eq_true,won_iff,First,Joint]
  exact ⟨fun h => ⟨fun ⟨i,l,e⟩ => h.2 i l e,h.1⟩,fun h =>
    ⟨h.2,fun i l e => h.1 ⟨i,l,e⟩⟩⟩

theorem longer (f g : Signal) {i n : Nat} (l : i≤n) :
    ∃ u, script f g n=script f g i++u := by
  induction n with
  | zero => rw [show i=0 by omega];exact ⟨[],by simp⟩
  | succ n ih =>
    by_cases b : i=n+1
    · rw [b];exact ⟨[],by simp⟩
    obtain ⟨u,h⟩ := ih (by omega)
    exact ⟨u++pair (f n) (g n),by rw [script,h,List.append_assoc]⟩

variable {x y : Row} {s : State} {u v : List Test} {n i t : Nat} {f g : Signal}

theorem prior (h : (tape (u++v)).Live x y s) :
    (tape u).Live x (Feedback.Control.Dense.load (tape v).tape y) s := by
  have e := h.base
  rw [Series.append,Device.tape_append] at e
  exact ⟨e,h.data⟩

theorem current (h : (machine f g n).Live x y 4) (l : i<n) :
    ∃ z, (tape (pair (f i) (g i))).Live (frame x (4*i)) z (level (won f g i) true) := by
  obtain ⟨u,e⟩ := longer f g l
  rw [machine,e,script,List.append_assoc] at h
  have a := prior (execute h)
  rw [length,show 2*(2*i)=4*i by omega,←machine,result] at a
  exact ⟨_,a⟩

theorem gate_time {a b p : Bool}
    (h : (tape (pair a b)).Live x y (level p true)) (l : t<52) :
    pulse x t ↔ t=26 ∧ p=false ∧ a=true ∧ b=true := by
  by_cases e : t<26
  · rw [pulse,Marker.Kind.first.exact h.split.1 e]
    simp [Marker.Kind.command,show t≠26 by omega]
  have w := (Feedback.Five.Latch.step h).split.1
  rw [show t=13*2+(t-26) by omega,pulse,Marker.Kind.first.advance,
    Marker.Kind.first.exact w (by omega),show 13*2+(t-26)=t by omega,
    show t-26=0 ↔ t=26 by omega]
  have r : (Test.mk false a).action (level p true)=Marker.Kind.first.wanted ↔
      p=false ∧ a=true := by cases p <;> cases a <;> decide +kernel
  rw [r]
  simp [Marker.Kind.command,Bool.true_eq, and_assoc]

theorem wires (h : (machine f g n).Live x y 4) (l : i<n) :
    run x (52*i) (-24*i-1)=f i ∧ run x (52*i+26) (-24*i-13)=g i := by
  obtain ⟨_,a⟩ := current h l
  have u := (reverse a).1
  have v := (reverse (Feedback.Five.Latch.step a)).1
  rw [←Recurrent.frame_add,frame] at v
  rw [frame] at u
  dsimp only at u v
  constructor
  · rw [←u];congr 1 <;> omega
  rw [←v];congr 1 <;> omega

theorem watch (h : (machine f g n).Live x y 4) (l : t<52*n) :
    pulse x t ↔ ∃ i, t=52*i+26 ∧ First f g i := by
  obtain ⟨_,u⟩ := current h (show t/52<n by omega)
  have w := gate_time u (show t%52<52 by omega)
  rw [pulse,←Marker.Kind.first.advance,show 13*(4*(t/52))+t%52=t by omega,←first_iff] at w
  rw [pulse,w]
  constructor
  · rintro ⟨e,g⟩
    exact ⟨_,by omega,g⟩
  rintro ⟨j,e,z⟩
  exact ⟨by omega,by rw [show t/52=j by omega];exact z⟩

end Rule30.Two.Renewal
