import Rule30.CompassBellCrestTempoFieldCarryChoralRun

/-! Apply the stronger strip at each of the incoming low pairs. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Choral
open Pulse (Word)
open Recur


open Rule30.HiddenTile (Strip)
open Rule30.HiddenTile.Pine (Below put tone)

def thread (p : Nat → Bool) (j : Int) : Nat → Row → Row
  | 0,y => y
  | n+1,y => thread p j n (put (j-↑n) (p n) y)

variable {x y : Row} {u : Line} {j : Int} {d : Bool}

theorem Has.push (h : Has x j u) (g : Below x j (put j d y)) :
    Has x (j-2) (shove u d) := by
  constructor
  · have p := Rule30.HiddenTile.Pace.join (l:=2) g.pair h.1 (by cases d <;> decide)
    rw [Nat.add_comm 2 u.size] at p
    exact p
  intro f
  change (x (j-2+↑(u.size+2:Nat)) || x (j-2+↑(u.size+2:Nat)+1))=true
  rw [show j-2+↑(u.size+2:Nat)=j+↑u.size by omega]
  exact h.2 f

theorem Has.rise (h : Has x j u) (g : Below x j (put j d y)) :
    Has (Rule30.step x) (j-1) (rise u d) := by
  have p := (h.push g).next (by unfold shove;simp)
  rwa [show j-2+1=j-1 by omega] at p

theorem pumpAdd (u : Line) (p : Nat → Bool) (t m n : Nat) :
    pump u p t (m+n)=pump (pump u p t m) p (t+m) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [←Nat.add_assoc,pump,ih,pump,Nat.add_assoc]

theorem series (u : Line) (p : Nat → Bool) (d n : Nat) :
    pump u p 0 (d*n)=stride u p d n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.mul_succ,pumpAdd,ih,Nat.zero_add,stride]

theorem drive (p : Nat → Bool) (n : Nat) (g : Below x j (thread p j n y))
    (h : Has x j u) :
    Below (run x n) (j-↑n) y ∧ Has (run x n) (j-↑n) (pump u p 0 n) := by
  induction n generalizing y with
  | zero => rw [Int.natCast_zero,Int.sub_zero];exact ⟨g,h⟩
  | succ n ih =>
    rw [thread] at g
    obtain ⟨a,b⟩ := ih g
    rw [run,pump,Nat.zero_add,show j-↑(n+1)=j-↑n-1 by omega]
    exact ⟨a.restore,b.rise a⟩

theorem primerEq (j : Int) (b : Bool) (n : Nat) (x : Row) :
    thread (primer b).testBit j n x=push j b n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [thread,push,ih]

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Choral
