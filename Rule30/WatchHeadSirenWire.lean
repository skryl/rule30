import Rule30.WatchHeadSirenLag

/-! A two-polarity transmission test. Replacements are diagnostic only. The delivery theorem uses the unedited trajectory. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower
open Pulse (Word)
open CTS (Program)
open Ruler (frame)
open Watched.Control (ground field clock push column backward periodic)

open Plan (Target)
open Siren (target)
open Watched (alarm)
open Mount (time)

def trial (x : Row) (j : Int) (b : Bool) : Row :=
  fun i => if i=j then b else x i

theorem identity (x : Row) (j : Int) : trial x j (x j)=x := by
  funext i
  rw [trial];split
  · subst i;rfl
  rfl

namespace Mount
variable {p : Program} {w : Word} (m : Mount p w)

def feed (k t : Nat) (b : Bool) :=
  trial (run m.x (time (p:=p) t)) (m.site k t) (b ^^ datum m.deck (m.deck.tap k))

def Wire (k t d : Nat) := ∀ b : Bool, run (m.feed k t b) d 2=b

theorem natural (k t : Nat) : m.feed k t (m.sensor k t)=run m.x (time (p:=p) t) := by
  rw [feed,raw,show ∀ b c : Bool, (b ^^ c ^^ c)=b by decide,identity]

theorem send {k t d : Nat} (w : m.Wire k t d) :
    run m.x (time (p:=p) t+d) 2=m.sensor k t := by
  rw [run_add,←m.natural k t,w]

theorem span {k t d : Nat} (w : m.Wire k t d) :
    m.site k t≤2+↑d := by
  apply Int.le_of_not_gt
  intro a
  have e : run (m.feed k t false) d 2=run (m.feed k t true) d 2 := by
    apply light_cone
    intro i _ g
    have n : i≠m.site k t := by omega
    rw [feed,feed,trial,trial,if_neg n,if_neg n]
  rw [w,w] at e
  contradiction

end Mount

variable {p : Target} {w : Word} {m : Board p w}

theorem travel (g : Fixed m) {i k t d : Nat} (a : Issued m i k t)
    (b : m.sensor k t=false) (z : m.Wire k t d) :
    2463*time (p:=(target p).prog) t≤2495*(d+162) := by
  have u := far g a b
  have v := m.span z
  omega

def Link (m : Board p w) (i k t d : Nat) :=
  Issued m i k t ∧ m.Wire k t d ∧
    enable (run m.x (time (p:=(target p).prog) t+d))

theorem delivered {i k t d : Nat} (s : Link m i k t d) :
    intake (run m.x (time (p:=(target p).prog) t+d)) ↔
      Siren.Output p (current p w i)=Siren.flag := by
  rw [intake,m.send s.2.1,sense m s.1]
  exact and_iff_right s.2.2

theorem report (h : awake m.x) {i k t d : Nat} (s : Link m i k t d)
    (g : quiet m.x (time (p:=(target p).prog) t+d)) :
    let u := time (p:=(target p).prog) t+d
    Watched.Control.First m.x (u+length (run m.x u (-4))) ↔
      Siren.Output p (current p w i)=Siren.flag := by
  let u := time (p:=(target p).prog) t+d
  have a : listening m.x := by obtain ⟨l,v,e,_⟩ := h;exact ⟨_,_,e⟩
  have f : quiet m.x (u+1) := by
    intro n b
    by_cases e : n=u
    · rw [e,Watched.alarm_iff]
      exact fun v => Bool.false_ne_true (s.2.2.2.1.symm.trans v.2)
    exact g n (by omega)
  dsimp only
  rw [←delivered s]
  constructor
  · intro z
    rw [←caught (available a u f s.2.2.1)]
    exact ⟨by rw [←run_add];exact z.1,fun j e => by rw [←run_add];exact z.2 _ (Nat.add_lt_add_left e u)⟩
  exact atFirst a _ g

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower
