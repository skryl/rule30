import Rule30.BobbinGuardBoard

/-! On a positive installation the selected X has exponentially
many earlier full eastern replays after initialization. On one
fixed negative installation, all tapes and phases have arbitrarily
late uniquely parsed appearances in the interiors of real waits. -/
namespace Rule30.ForwardLoom.Bobbin.Guard
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word line)
open Queue.Binary (age body)
open QueueVeto.Compare (Board)
open QueueVeto.Bobbin (speed rate)
open Fifo.Lace (Pairs same)
open Fifo.Lace.Return (input row board index width)
set_option Elab.async false
set_option maxRecDepth 12000

def selected (u : Pairs) := line source (input u) (index u.length)
def moment (u : Pairs) := age (index u.length) (selected u)
def copyTime (u : Pairs) (i : Nat) := rate*prior (index u.length+1) (moment u) i

variable {u : Pairs} {i r : Nat}

theorem gap (u : Pairs) : (input u).length+3≤index u.length := by
  rw [input,Fifo.load.length,(Fifo.Lace.Return.encoded u).1,index]
  omega

theorem needed (h : same u) (r : Nat) :
    First (board u).baseClock (index u.length) r (selected u) ↔ width u.length+1≤r := by
  have s : (selected u).length=width u.length := Fifo.Lace.Return.sizeAt u h
  have g := gap u
  have a := (Fifo.BoardTail.prior (input u) (index u.length)).resolve_left
    (by omega)
  change Fifo.BoardTail.padded (selected u) at a
  rcases a with z|⟨x,z⟩
  · rw [z,List.length_nil,width] at s;omega
  rw [z,padded]
  rw [z,List.length_append,show [false].length=1 from rfl] at s
  omega

theorem abundance (h : same u) :
    2^(width u.length-1)≤count (index u.length+1) (moment u) := by
  have s : (selected u).length=width u.length := Fifo.Lace.Return.sizeAt u h
  have g := many (index u.length) 1 (selected u) (by rw [s,width];omega)
  rwa [s] at g

theorem earlierCopies (h : same u) (l : i<2^(width u.length-1)) :
    let b := board u
    let w := input u
    let t := Board.commandAt w (index u.length)
    Board.commandAt w 0<copyTime u i ∧ copyTime u i<t ∧
      (∀ j,Queue.Flare.Focus.Path.live source w j → copyTime u i≠Board.commandAt w j) ∧
      ∀ δ x,b.pin≤x →
        run (row u) (copyTime u i+δ) (b.point (copyTime u i+δ) x)=
        run (row u) (t+δ) (b.point (t+δ) x) := by
  obtain ⟨a,e⟩ := candidate (board u).baseClock (Nat.lt_of_lt_of_le l (abundance h))
  have z := afterLaunch (gap u) (Nat.le_of_lt a) e
  have m := Fifo.Lace.Return.matchesAt u
  have q : Queue.Flare.Focus.Path.live source (input u) (index u.length) :=
    m.activeTo _ (Nat.le_succ _)
  dsimp only
  rw [nominal (board u) (m.activeTo 0 (Nat.zero_le _)),nominal (board u) q,
    Fifo.Lace.Return.installed]
  exact ⟨Nat.mul_lt_mul_of_pos_left z speed,Nat.mul_lt_mul_of_pos_left a speed,
    falseLaunch (board u) a e,physicalEcho (board u) e⟩

theorem separate (h : same u) (e : r<i) (l : i<2^(width u.length-1)) :
    copyTime u i<copyTime u r :=
  Nat.mul_lt_mul_of_pos_left (decreasing e (Nat.lt_of_lt_of_le l (abundance h))) speed

theorem everyPhase (g : ¬same u) (N : Nat) :
    ∃ j,N<j ∧ Window u j ∧
      ∀ (v : Word),v.length≤N → ∀ a : Fifo.Digit,∃ k n,
        Fifo.phase k=a ∧ During u j n ∧ Reads u k n v ∧
        Insert (clock u) source (input u) j k n v := by
  obtain ⟨j,l,z,r⟩ := simultaneous g N
  refine ⟨j,l,z,?_⟩
  intro v b a
  obtain ⟨k,n,p,f⟩ := r v b a
  exact ⟨k,n,p,during f.1 f.2.1,by rw [Reads,observed];exact parsed f,f⟩

def fixed : Pairs := [(true,false)]

theorem fixedRun (N : Nat) :
    (board fixed).Witness (input fixed) ∧
    (∀ i,¬Watched.alarm.fires (run (row fixed) i) ∧ line source (input fixed) i≠[]) ∧
    ∃ j k n m,N<j ∧ Window fixed j ∧ Complete fixed j k n (three N) (5*N+17) m ∧
      Play fixed n (5*N+17) m ∧ Finished fixed m ∧
      ∀ i≤5*N+17,∃ q,Play fixed n i q ∧ During fixed j q ∧
        Reads fixed (k+i) q (line source (three N) i) := by
  have g : ¬same fixed := by simp [fixed,same]
  refine ⟨Fifo.Lace.Return.certificate fixed,fun i => ?_,longRun g N⟩
  have z := Fifo.Lace.Return.quietGrowth fixed g i
  exact ⟨z.1,z.2.1⟩

end Rule30.ForwardLoom.Bobbin.Guard
