import Rule30.FlareForestCode

namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Forest
open CTS (Program Config next halted initial)
set_option Elab.async false

open Prefix (alarm)
open Intercept (tickAt)

def Active (p : Program) (w : Word) (j : Nat) :=
  ∀ i<j, ¬halted (rows p 0 w i)

def Track {p : Program} (c : Config p) (x : Row) (j : Nat) :=
  ∃ w, Active p w j ∧ c=rows p 0 w j ∧ x=run (row p w) (tickAt j)

variable {p : Program} {w : Word} {j : Nat} {c d : Config p} {x : Row}

theorem Active.bound (a : Active p w j) (l : Aligned p) (z : persistent p w=false) :
    j≤allot p w.length := by
  obtain ⟨t,u,b⟩ := expires (a:=0) (w:=w) (e:=w.length) (n:=p.size) l (by simp) z
  have f : j≤t := Nat.le_of_not_lt (fun e => a t e b)
  exact Nat.le_trans f u

theorem Track.functional (h : Track c x j) (g : Track d x j) : c=d := by
  obtain ⟨u,_,rfl,rfl⟩ := h
  obtain ⟨v,_,rfl,e⟩ := g
  by_cases z : u=v
  · rw [z]
  have b := distinguish p z (tickAt j)
  rw [encoded,encoded] at b
  exact False.elim (b e)

theorem Track.finish (h : Track c x j) (l : Aligned p) (b : halted c) :
    alarm.eventually x := by
  obtain ⟨w,a,rfl,rfl⟩ := h
  have z := (classification l w).mp ⟨j,by rw [←zero];exact b⟩
  have e : tickAt j≤tickAt (allot p w.length)+40 := by
    have := a.bound l z;unfold tickAt;omega
  refine ⟨tickAt (allot p w.length)+40-tickAt j,?_⟩
  rw [←run_add,Nat.add_sub_of_le e]
  exact (firstLamp z).1

theorem Track.advance (h : Track c x j) (l : Aligned p) (b : ¬halted c) :
    Track (next c) (run x 572) (j+1) ∧ ∀ i<572,¬alarm.fires (run x i) := by
  obtain ⟨w,a,rfl,rfl⟩ := h
  have g : Active p w (j+1) := by
    intro i e
    by_cases z : i=j
    · subst i;exact b
    exact a i (by omega)
  constructor
  · refine ⟨w,g,?_,?_⟩
    · rw [rows,rows,compose];rfl
    rw [←run_add,show tickAt j+572=tickAt (j+1) by unfold tickAt;omega]
  intro i u
  rw [←run_add]
  cases z : persistent p w
  · have f := g.bound l z
    exact (firstLamp z).2 _ (by unfold tickAt;omega)
  exact fun f => (steadyColumn z).2 ⟨_,(Prefix.fires _).mp f⟩

def simulation (l : Aligned p) : Simulation (@next p) halted alarm where
  Rel c x := ∃ j,Track c x j
  finish := by
    rintro c x ⟨j,h⟩ b
    exact h.finish l b
  advance := by
    rintro c x ⟨j,h⟩ b
    obtain ⟨g,k⟩ := h.advance l b
    exact ⟨572,by decide,⟨_,g⟩,k⟩

def certificate (l : Aligned p) : CTS.Certificate p where
  encoding := code p
  detector := alarm
  sim := simulation l
  init := by
    intro w
    refine ⟨0,w,fun i h => False.elim (by omega),?_,?_⟩
    · rw [rows,iterateSource,zero]
    rw [encoded];rfl

theorem correct (l : Aligned p) (w : Word) :
    Halts next halted (initial p w) ↔ alarm.eventually ((code p).row w) :=
  (certificate l).correct w

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Forest
