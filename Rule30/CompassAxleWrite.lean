import Rule30.CompassAxleCycle

/-!
The pair keeps moving east on successive return legs. Its current
lag remains valid at the new opening because that opening lies
deeper than even the stop contact of the survey.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Axle

open Queue (budget body data)
open Pulse (Word)
open CTS (Program)
open ForwardEdge (Port At)
open ForwardBounce (Desk AtLevel stage scale level coast)
open ForwardRhythm (Active unit width)
open Winch (Pause)

inductive Write (d : Nat) : Word → Desk → Int → Desk → Int → Prop
  | idle {a x} : Write d [] a x a x
  | put {a x z y v t b u l} : l≠[] → Probe d a x z y v →
      Return (budget d 1) (body l) y v t u → Pause d z.pose t b → Write d l a x b u

variable {d n O t : Nat} {x y u : Int} {a b c : Desk} {z : Port}
  {p : Program} {w l : Word}

theorem Write.unique (f : Write d l a x b y) (g : Write d l a x c u) : b=c ∧ y=u := by
  cases f with
  | idle =>
    cases g with
    | idle => exact ⟨rfl,rfl⟩
    | put h => exact False.elim (h rfl)
  | put h i j k =>
    cases g with
    | idle => exact False.elim (h rfl)
    | put _ i' j' k' =>
      obtain ⟨rfl,rfl,rfl⟩ := i.unique i'
      obtain ⟨rfl,rfl⟩ := j.unique j'
      exact ⟨k.unique k',rfl⟩

theorem Write.moves (f : Write d l a x b y) : a.time≤b.time ∧ a.lag≤b.lag := by
  cases f with
  | idle => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | put _ i _ k =>
    obtain ⟨_,_,h,_⟩ := i
    have g := h.moves
    have l := k.moves
    constructor <;> omega

theorem deep (n : Nat) (w l : Word) :
    level n w+2<ForwardBounce.depth (address n w) l := by
  unfold level Queue.limit address ForwardBounce.depth
  split <;> omega

theorem rejoin (h : At p O z (level n w+2) (92*scale n w))
    (e : budget (data p).length (92*scale n w)+t=
      budget (data p).length (stage (address n w) l)) :
    ∃ b, Pause (data p).length z.pose t b ∧
      Active p O false (address n w) l b (width (data p).length (address n w)) := by
  let T := stage (address n w) l
  let d := (data p).length
  have date := h.date
  have u : O+z.pose.time≤T := by
    by_cases k : T<O+z.pose.time
    · have j := ForwardLocal.less d k
      rw [date] at j
      change budget d (92*scale n w)+t=budget d T at e
      omega
    omega
  let y := T-O
  have k : O+y=T := by unfold y;omega
  have i : z.pose.time≤y := by omega
  have r : budget d (y-z.pose.time)=t := by
    change budget d (92*scale n w)+t=budget d T at e
    rw [←date,show T=O+z.pose.time+(y-z.pose.time) by omega,
      ForwardDuet.times d (O+z.pose.time)] at e
    omega
  have j := h.level
  rw [←date] at j
  have g : AtLevel T (ForwardBounce.depth (address n w) l) := ForwardBounce.point_depth false _ _
  rw [←k] at g
  refine ⟨coast d z.pose y,⟨?_,rfl,?_⟩,
    (ForwardRhythm.ready h).move j i g (Nat.le_of_lt (deep ..)),?_,rfl⟩
  · rw [←r,←ForwardDuet.times,Nat.add_sub_of_le i]
    rfl
  · simp only [coast,r]
  · simpa [coast,ForwardRhythm.point,ForwardRhythm.base] using k

theorem write (h : Active p O false n w a x) (l : Word) (g : 0<n) :
    ∃ b y m, Write (data p).length l a x b y ∧ Active p O false m (w++l) b y ∧ n≤m := by
  by_cases e : l=[]
  · rw [e,List.append_nil]
    exact ⟨_,_,n,.idle,h,Nat.le_refl _⟩
  obtain ⟨z,f,j⟩ := probe h
  obtain ⟨t,r,u⟩ := cycle (data p).length n w l e g
  obtain ⟨b,g,k⟩ := rejoin j u
  exact ⟨_,_,_,.put e f r g,k,by unfold address;omega⟩

end Rule30.Rotor.Front.Pair.Compass.Axle
