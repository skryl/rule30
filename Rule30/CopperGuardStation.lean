import Rule30.CopperGuardSingle

/-!
A single stationary cell suffices during a challenge. The first
possible flag arrival is unchanged. This observation still requires
a true launch, a trial origin and the location of this one cell.
-/
namespace Rule30.Rotor.Front.Pair.Compass.CopperGuard
open Queue (Panel panel)
open Pulse (Word)
open Plan (Target)
open CTS (initial next)
open Seal (state)
open Siren (Tape First after)
open Ruler (frame)
open Copper (site)

def prelude (q : Panel) (j : Nat) := q.distance j/2-2

theorem room (q : Panel) (j : Nat) : j+4≤q.distance (j+1) := by
  have a := Copper.spacing q 0 (j+1)
  rw [Nat.zero_add] at a
  have b : 3≤q.distance 0 := by
    rw [Tally.Board.distance,Nat.add_zero]
    have := q.room
    omega
  omega

theorem singleTest (q : Panel) (j n : Nat) (u : Tape) :
    let y := frame (q.deck j (render u)) (test q j n)
    let z := fun i => run y i (site q (j+1)+2)
    (Single z ↔ u.head?=some none) ∧
      (Single z → Prefix z (prelude q (j+1))) := by
  have a := readout q j n u
  have l := room q j
  have e := (q.geometry (j+1)).2.1
  let y := frame (q.deck j (render u)) (test q j n)
  have b : y (q.tap (j+1))=false → y (q.tap (j+1)-1)=false := by
    intro h
    have c := a.2.1.mp h
    rcases u with _|⟨_|d,v⟩
    · contradiction
    · obtain ⟨i,z,g⟩ := positive q j n ([true,true,false]++render v)
      exact (Copper.reach q _ (j+1) _ g z).2.2.2
    cases c
  obtain ⟨k,g⟩ := (q.blank ..).mp a.1
  have s := singleCrossing k g b (prelude q (j+1))
    (by unfold prelude;omega) (by unfold prelude;omega)
  rw [show q.source-↑(prelude q (j+1))=site q (j+1)+2 by unfold prelude site;omega] at s
  exact ⟨s.1.trans a.2.1,fun h => s.2 (s.1.mp h)⟩

variable (p : Target) (w : Word)

def reading (m t n : Nat) (i : Nat) :=
  run (input p w) (startTime p m t n+i) (center p m t n+2)

def Solo (m t n : Nat) := Single (reading p w m t n)

theorem receiveSolo {m t : Nat} (h : At p w (4*m) t) (n : Nat) :
    (Solo p w m t n ↔ Ring p w m t n) ∧
      (Solo p w m t n →
        Prefix (reading p w m t n) (prelude (panel (target p).prog) (12*m+1))) := by
  obtain ⟨_,u,e⟩ := packets p w m
  let q := panel (target p).prog
  have b : (after (start p w) (4*m)).tape=render u := by rw [e];rfl
  have g : reading p w m t n=(fun i =>
      run (frame (q.deck (12*m) (render u)) (test q (12*m) n)) i
        (site q (12*m+1)+2)) := by
    funext i
    rw [reading,run_add,center,Int.add_right_comm,←shiftRun,startTime,
      Ruler.add,atPacket p w h,b]
  rw [link p w h n,emitted p w h b,Solo,g]
  exact singleTest q (12*m) n u

theorem firstSolo (i : Nat) (h : First p (initial p.prog w) i) :
    ∃ v, after (initial p.prog w) i=state p i (true::v) ∧
      let M := i+1+v.length
      (∃ t, At p w (4*M) t ∧ ∀ n, Solo p w M t n) ∧
      (∀ m<M, ∀ t, At p w (4*m) t → ∀ n, ¬Solo p w m t n) := by
  obtain ⟨v,e,⟨t,k,s⟩,d⟩ := firstRing p w i h
  exact ⟨v,e,⟨t,k,fun n => (receiveSolo p w k n).1.mpr (s n)⟩,
    fun m l u g n b => d m l u g n ((receiveSolo p w g n).1.mp b)⟩

theorem detectsSolo (n : Nat) :
    Halts next p.marked (initial p.prog w) ↔
      ∀ b, ∃ m≥b, ∃ t, At p w (4*m) t ∧ Solo p w m t n := by
  rw [detectsRing p w n]
  constructor
  · intro h b
    obtain ⟨m,l,t,g,f⟩ := h b
    exact ⟨m,l,t,g,(receiveSolo p w g n).1.mpr f⟩
  intro h b
  obtain ⟨m,l,t,g,f⟩ := h b
  exact ⟨m,l,t,g,(receiveSolo p w g n).1.mp f⟩

end Rule30.Rotor.Front.Pair.Compass.CopperGuard
