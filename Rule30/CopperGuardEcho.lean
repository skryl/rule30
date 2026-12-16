import Rule30.CopperGuardFlight

/-!
Every aligned physical packet launch is tested by exactly the same
rule. No old-end search is part of the challenge.
-/
namespace Rule30.Rotor.Front.Pair.Compass.CopperGuard
open Pulse (Word)
open Plan (Target)
open Queue (panel launch)
open Siren (Tape train after plain)
open Ruler (frame)
open CTS (next initial)

variable (p : Target) (w : Word)

theorem atPacket {m t : Nat} (h : At p w (4*m) t) :
    frame (input p w) t=(panel (target p).prog).deck (12*m)
      (after (start p w) (4*m)).tape := by
  obtain ⟨_,n,rfl,g⟩ := clock p w h
  have b := Forward.startRow p w n
  rw [Nat.zero_add,g,show 3*(4*m)=12*m by omega] at b
  exact b

def SeenAt (m t n : Nat) :=
  let q := panel (target p).prog
  let T := t+test q (12*m) n
  run (input p w) T (q.tap (12*m+1)+↑T)=false

theorem emitted {m t : Nat} {u : Tape} (h : At p w (4*m) t)
    (e : (after (start p w) (4*m)).tape=render u) (n : Nat) :
    SeenAt p w m t n ↔ u.head?=some none := by
  unfold SeenAt
  dsimp only
  rw [←Ruler.frame,Ruler.add,atPacket p w h,e]
  exact (readout _ _ _ _).2.1

theorem genuine {m t n : Nat} (h : At p w (4*m) t) (a : SeenAt p w m t n) :
    ∃ i, i+1≤m ∧ p.marked (after (initial p.prog w) i) := by
  obtain ⟨j,u,f⟩ := packets p w m
  have q : (after (start p w) (4*m)).tape=render u := by rw [f];rfl
  have e := (emitted p w h q n).mp a
  have d : Has (after (start p w) (4*m)).tape none := by
    rw [q,complete]
    rcases u with _|⟨_|_,_⟩ <;> simp_all
  obtain ⟨i,k,g⟩ := (onset p w (4*m)).mp d
  exact ⟨i,by omega,g⟩

theorem arrivals (h : Halts next p.marked (initial p.prog w)) (n b : Nat) :
    ∃ m≥b, ∃ t≥4*m, At p w (4*m) t ∧ SeenAt p w m t n ∧
      let q := panel (target p).prog
      let y := frame (input p w) (t+test q (12*m) n)
      q.touch y (12*m+12*(n+1)) ∧
        ∀ i, 2*i<12*n+11 →
          let r := q.tap (12*m+1)
          Copper.west y r i=false ∧ Copper.west (Copper.flip y r) r i=true := by
  obtain ⟨m,l,u,f⟩ := unlimited p w h n b
  have g : (after (start p w) (4*m)).tape=render (train (n+1)++u) := by rw [f];rfl
  obtain ⟨t,a⟩ := Siren.complete (ready p w) (m:=4*m) (by
    rw [g,Siren.more,List.cons_append,render,letter,flag];simp)
  refine ⟨m,l,t,(Siren.sound (ready p w) a).1,a,(emitted p w a g n).mpr
    (by rw [Siren.more];rfl),?_⟩
  dsimp only
  rw [Ruler.add,atPacket p w a,g]
  exact ⟨depth _ _ _ _,veto _ _ _ _⟩

theorem recurring (n : Nat) :
    Halts next p.marked (initial p.prog w) ↔
      ∀ b, ∃ m≥b, ∃ t, At p w (4*m) t ∧ SeenAt p w m t n := by
  constructor
  · intro h b
    obtain ⟨m,l,t,_,a,g,_⟩ := arrivals p w h n b
    exact ⟨m,l,t,a,g⟩
  intro h
  obtain ⟨m,_,t,a,g⟩ := h 0
  obtain ⟨i,_,z⟩ := genuine p w a g
  exact ⟨i,z⟩

end Rule30.Rotor.Front.Pair.Compass.CopperGuard
