import Rule30.ForwardTandemCursor
import Rule30.CompassQueueEchoRun

/-!
Each walk stops at the next strict record of the blank band.
On a stream position with odd part 2m+1 and low power 2^j,
this takes exactly 2^j strobes. The phase reports that gap
modulo seven. Only the current anchor and current row are tested.
-/
namespace Rule30.ForwardTandem
open Rotor.Front.Pair.Compass
open Queue (panel)
open CTS (Program)

structure Aligned (p : Program) (L : Film) (a : Cursor) (s : Nat) : Prop where
  positive : 0<s
  future : ∀ t, L (a.time+t)=(panel p).stream (s+t)
  high : High (L a.time) a.ray

variable {L : Film} {p : Program} {a : Cursor} {s j m : Nat}

theorem top (p : Program) (j m : Nat) :
    High ((panel p).stream (2^j*(2*m+1))) ((panel p).tap j) := by
  have z := (panel p).tagged j m
  have t := (panel p).geometry j
  have e : (panel p).source= -2 := rfl
  exact ⟨by omega,z.2,(((panel p).blank ..).mp z.1).2⟩

theorem present (p : Program) (s : Nat) (u : 0<s) :
    ∃ i, High ((panel p).stream s) i := by
  obtain ⟨j,m,rfl⟩ := Ruler.decompose s u
  exact ⟨_,top p j m⟩

theorem Aligned.now (h : Aligned p L a s) : L a.time=(panel p).stream s := h.future 0

theorem Aligned.anchor (h : Aligned p L a s) (e : s=2^j*(2*m+1)) :
    a.ray=(panel p).tap j := by
  have z := h.high
  rw [h.now,e] at z
  exact z.unique (top p j m)

theorem Aligned.new (h : Aligned p L a s) (e : s=2^j*(2*m+1)) :
    blank (L (a.time+2^j)) a.ray=true := by
  have z : s+2^j=2^j*(2*m+1+1) := by rw [e,Nat.mul_succ (2^j) (2*m+1)]
  have c := ((panel p).reset (2^j*(2*m+1+1)) j).mpr (Nat.dvd_mul_right ..)
  rw [h.anchor e,h.future,z,clear]
  intro i lo hi
  by_cases d : i=(panel p).tap j
  · rw [d,(panel p).active,decide_eq_false (by omega)]
  exact (((panel p).blank ..).mp c).2 i (by omega) hi

theorem Aligned.before (h : Aligned p L a s) (e : s=2^j*(2*m+1)) (u : Nat)
    (pos : 0<u) (lt : u<2^j) : blank (L (a.time+u)) a.ray=false := by
  rw [h.anchor e,h.future]
  by_cases b : blank ((panel p).stream (s+u)) ((panel p).tap j)=true
  · have c := ((panel p).reset (s+u) 0).mpr (by simp)
    have z : 2^j∣s+u := by
      apply ((panel p).reset ..).mp
      apply ((panel p).blank ..).mpr
      exact ⟨(((panel p).blank ..).mp c).1,
        fun i lo hi => (clear ..).mp b i (Int.le_of_lt lo) hi⟩
    have k : 2^j∣s := by rw [e];exact Nat.dvd_mul_right ..
    have d := Nat.le_of_dvd pos ((Nat.dvd_add_iff_right k).mpr z)
    omega
  simp_all

theorem Aligned.link (h : Aligned p L a s) (e : s=2^j*(2*m+1)) (r : Rate) (t : Nat) :
    ∃ b, Link L r a t b (walk r ⟨a.time,t,0⟩ (2^j)).follow (2^j%7) ∧
      Aligned p L b (s+2^j) := by
  let c : Place := ⟨a.time,t,0⟩
  have v := h.new e
  have g : Chase L a.ray r c (walk r c (2^j)) :=
    chase r (Nat.two_pow_pos _) v (h.before e)
  have pos : 0<s+2^j := Nat.add_pos_left h.positive _
  obtain ⟨i,u⟩ := present p _ pos
  rw [←h.future] at u
  have d : i<a.ray := by
    by_cases z : a.ray≤i
    · have f := (clear ..).mp v i z u.1
      rw [u.2.1] at f
      contradiction
    omega
  let b : Cursor := ⟨a.time+2^j,i⟩
  obtain ⟨x,y⟩ := motion r c (2^j)
  refine ⟨b,⟨(walk r c (2^j)).phase,?_,u.find (Int.le_of_lt d) h.high.1,?_⟩,pos,?_,u⟩
  · change Chase L a.ray r c ⟨c.lead+2^j,(walk r c (2^j)).follow,(walk r c (2^j)).phase⟩
    rw [←x];exact g
  · rw [y]
    change 2^j%7=(0+2^j)%28%7
    omega
  intro t
  change L (a.time+2^j+t)=_
  rw [Nat.add_assoc,h.future,Nat.add_assoc]

theorem Aligned.hop (h : Aligned p L a s) (e : s=2^j*(2*m+1)) :
    ∃ b, Hop L a b (2^j%7) ∧ Aligned p L b (s+2^j) := by
  have u := h.link e none 0
  simp only [resting] at u
  exact u

theorem Aligned.power (h : Aligned p L a (2^j)) :
    ∃ b, Hop L a b (2^j%7) ∧ Aligned p L b (2^(j+1)) := by
  have u := h.hop (by simp : 2^j=2^j*(2*0+1))
  rw [Queue.repeated] at u
  exact u

end Rule30.ForwardTandem
