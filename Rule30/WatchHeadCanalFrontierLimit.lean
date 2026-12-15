import Rule30.WatchHeadCanalFrontierTable

/-!
The autonomous sixteen-bit Canal packet attains the fastest possible
first hit compatible with the entire phase-11 western half-line.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Frontier
open Packet

variable {x : Row} {b : Int}

theorem ready (h : Lower x b 11) : Holds first x (b-41) := by
  have a : ∀ i : Fin 41, (0xb43a3761b3:Nat).testBit i.val=ground 11 (40-i.val) :=
    by decide +kernel
  refine ⟨0xb43a3761b3,by decide,?_⟩
  intro i hi
  change i<41 at hi
  rw [show b-41+1+↑i=b-↑(40-i:Nat) by omega,h]
  exact a ⟨i,hi⟩

theorem transit (h : Lower x b 11) :
    trace x (b-41) 12 129 ∧ Lower (run x 129) (b-41) 11 := by
  have z := sound h.west (ready h) checked
  rw [duration] at z
  exact ⟨z,z.2.phase (by decide)⟩

theorem shield (h : Lower x b 11) (n : Nat) :
    (∀ u<129*n, ¬hit (run x u) (b-41*↑n)) ∧
    Lower (run x (129*n)) (b-41*↑n) 11 := by
  induction n generalizing x b with
  | zero =>
    rw [Int.natCast_zero,Int.mul_zero,Int.sub_zero,Nat.mul_zero]
    exact ⟨fun _ l => by omega,h⟩
  | succ n ih =>
    obtain ⟨q,f⟩ := transit h
    obtain ⟨r,v⟩ := ih f
    rw [show b-41*↑(n+1:Nat)=b-41-41*↑n by omega,show 129*(n+1)=129+129*n by omega,
      run_add]
    refine ⟨?_,v⟩
    intro i l
    by_cases g : i<129
    · exact q.dark n _ g
    rw [show i=129+(i-129) by omega,run_add]
    exact r _ (by omega)

theorem earliest (h : Lower x b 11) (n u : Nat) (a : hit (run x u) (b-41*↑n)) :
    129*n≤u := by
  exact Nat.le_of_not_lt fun l => (shield h n).1 u l a

def send (b : Int) (tail : Row) : Row := fun i =>
  if i≤b then ground 11 (b-i).toNat
  else if i≤b+16 then (0xadb : Nat).testBit (i-b-1).toNat else tail i

theorem launched (b : Int) (tail : Row) : Pulse (send b tail) b := by
  constructor
  · intro i
    rw [send,if_pos (by omega),show (b-(b-↑i)).toNat=i by omega]
  intro i hi
  rw [send,if_neg (by omega),if_pos (by omega),show (b+1+↑i-b-1).toNat=i by omega]

theorem sharp (b : Int) (tail : Row) :
    (∀ x, Lower x b 11 → ∀ n u : Nat, hit (run x u) (b-41*↑n) → 129*n≤u) ∧
    (∃ x, Lower x b 11 ∧ (∀ i>b+16, x i=tail i) ∧
      ∀ n : Nat, First x (b-41*↑n) (129*n)) := by
  refine ⟨fun _ h => earliest h,send b tail,(launched b tail).1,?_,fun n =>
    ((launched b tail).arrival n).1⟩
  intro i h
  rw [send,if_neg (by omega),if_neg (by omega)]

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Frontier
