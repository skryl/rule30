import Rule30.QueueVetoUniformExchange

/-! Eight western cells relay a single update of the rank to a protected output. The entire earlier lower drive is independent of the unknown east. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Strike
open Pulse (Word)
open Fast (Clock Top)
open Ruler (frame)
open Flare.Focus.Path (state live plus successor)
open Binary (age parse Move)
open Tower.Sentry.Canal hiding first
open Repetition
open Copper.Pad (program first second)
open QueueVeto.Frontier (train crown ref pin ready rank power command pulse reach half data)
open QueueVeto.Parity (bit odd total)
open CyclicScan
set_option maxRecDepth 4096

open HiddenTile

def basic (x : Row) (j : Int) := Strip x j 8 234
def drive (t : Nat) := Vote.evolve 234 t%4

private theorem extend {x : Row} {k p : Nat} {d : Int}
    (l : p<2^k) (h : Strip x d k p) (m : Nat) :
    ∃ u<2^m, Strip x d (k+m) (p+2^k*u) := by
  induction m with
  | zero => exact ⟨0,by decide,by simpa⟩
  | succ m ih =>
    obtain ⟨u,a,r⟩ := ih
    have g : p+2^k*u<2^(k+m) := by
      rw [Nat.pow_add]
      exact Nat.lt_of_lt_of_le (show p+2^k*u<2^k*(u+1) by rw [Nat.mul_succ];omega)
        (Nat.mul_le_mul_left _ a)
    rcases r.branch with f|f
    · refine ⟨u,by rw [Nat.pow_succ];omega,?_⟩
      rwa [Nat.mod_eq_of_lt g] at f
    refine ⟨u+2^m,by rw [Nat.pow_succ];omega,?_⟩
    rw [Nat.mod_eq_of_lt g] at f
    rw [Nat.mul_add,←Nat.pow_add,show p+(2^k*u+2^(k+m))=2^(k+m)+(p+2^k*u) by omega]
    exact f

set_option maxHeartbeats 1200000 in
theorem checked : ∀u : Fin 32,
    let a := 234+2^8*u.val
    (∀i : Fin 6, Vote.evolve a i.val%4=drive i.val) ∧
    (Vote.evolve a 6).testBit 0=(Vote.evolve a 1).testBit 8 := by decide +kernel

variable {x y : Row} {j : Int}

theorem basic.path (h : basic x j) :
    (∀i<6, Strip (frame x i) j 2 (drive i)) ∧
    frame x 6 j=frame x 1 (j+8) := by
  obtain ⟨u,a,r⟩ := extend (by decide : 234<2^8) h 5
  have t (i : Nat) : Strip (frame x i) j (13-2*i) (Vote.evolve (234+2^8*u) i) := by
    induction i with
    | zero => rw [Ruler.origin];exact r
    | succ i ih =>
      rw [show 13-2*(i+1)=13-2*i-2 by omega]
      exact ih.next
  have c := checked ⟨u,a⟩
  refine ⟨fun i l => (t i).trim (by omega) (c.1 ⟨i,l⟩),?_⟩
  have k := (t 6) 0 (by decide)
  rw [Int.natCast_zero,Int.add_zero] at k
  exact (k.trans c.2).trans ((t 1) 8 (by decide)).symm

theorem basic.below (h : basic x j) (g : basic y j) (e : ∀i<j,y i=x i)
    (t : Nat) (l : t≤6) : ∀i<j,frame y t i=frame x t i := by
  induction t with
  | zero => rw [Ruler.origin,Ruler.origin];exact e
  | succ t ih =>
    have z (i : Int) (a : i<j+2) : frame y t i=frame x t i := by
      by_cases k : i<j
      · exact ih (by omega) _ k
      rw [show i=j+↑(i-j).toNat by omega,g.path.1 _ (by omega) _ (by omega),
        h.path.1 _ (by omega) _ (by omega)]
    intro i a
    rw [HiddenTile.advance,HiddenTile.advance x t,z _ (by omega),z _ (by omega),z _ (by omega)]

theorem basic.edit (h : basic x j) :
    basic (Copper.flip x (j+8)) j ∧
    frame (Copper.flip x (j+8)) 6 j= !frame x 6 j ∧
    ∀i<j,frame (Copper.flip x (j+8)) 6 i=frame x 6 i := by
  have z (i : Int) (l : i<j+8) : Copper.flip x (j+8) i=x i := by rw [Copper.flip,if_neg (by omega)]
  have f : basic (Copper.flip x (j+8)) j := fun i l => (z _ (by omega)).trans (h _ l)
  have g : Rightmost (Copper.flip x (j+8)) x (j+8) :=
    ⟨by simp [Copper.flip],fun i l => by rw [Copper.flip,if_neg (by omega)]⟩
  refine ⟨f,?_,h.below f (fun i l => z _ (by omega)) _ (by decide)⟩
  rw [f.path.2,h.path.2]
  exact Bool.eq_not_of_ne (Ruler.front g 1).1

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Strike
