import Rule30.BobbinRelayRailTwentyThreeParallelFieldCrystalDialControl

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
The whole finite register prefix re-enters. Every block of 2^k incoming
pulses advances the stored pair by one modulo four. New suffix contents
need no restoration or assumption for the next update.
-/

namespace Field.Crystal.Dial
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r l m w j : Nat} {u v z a b : Trace}

variable {p : Source} {a₀ b₀ : Bool}

theorem Feeds.rest (h : Feeds p x n (j+i)) :
    Feeds p (steps x (time p j)) n i := by
  rw [Feeds,time,Nat.mul_add,steps_add,Nat.add_comm (p.word.length*j),Profile.join,
    reverse_cancel,route,Nat.add_comm j i,append_train] at h
  have a : (trace (steps (steps x (p.word.length*j)) (p.word.length*i)) n
    (p.word.length*i)).length=(Twin.train p.word [] i).length :=
    (Counter.size _ _ _).trans (size p i).symm
  exact (List.append_inj h a).1

theorem turn (p : Source) (k : Nat) (a : Bool) :
    ∀j<pin p (k+1),cell p (2^k+phase p k a) j=cell p (phase p k (!a)) j := by
  intro j hj
  by_cases g : delta p k 0=a
  · rw [phase,phase,if_pos g,if_neg (by rw [g];cases a <;> decide),Nat.add_zero]
  have f : delta p k 0= !a := (by decide : ∀u v : Bool,u≠v → u= !v) _ _ g
  rw [phase,phase,if_neg g,if_pos f,←Nat.mul_two,←Nat.pow_succ]
  exact low p (k+1) _ hj

theorem reload (f : ∀j<pin p (k+1),x (n+j)=cell p (phase p k a₀) j)
    (g : x (n+pin p (k+1))=b₀) :
    drop x n=install p k a₀ b₀ (drop x (n+pin p (k+1)+1)) := by
  funext j
  rw [install,payload,Rec.concat]
  by_cases e : j<pin p (k+1)
  · rw [if_pos e]
    exact f _ e
  rw [if_neg e,Rec.concat]
  by_cases d : j=pin p (k+1)
  · rw [d,if_pos (by omega)]
    exact g
  rw [if_neg (by omega),drop,drop]
  congr 1
  omega

theorem advance (h : Feeds p x n (2^k+i)) (d : drop x n=install p k a₀ b₀ s) :
    let y := steps x (time p (2^k))
    Feeds p y n i ∧
      drop y n=install p k (!a₀) (b₀ ^^ a₀) (drop y (n+pin p (k+1)+1)) := by
  refine ⟨h.rest,reload ?_ ?_⟩
  · intro j hj
    rw [read h (by omega : 2^k≤2^k+i) d _ hj,turn _ _ _ _ hj]
  have eq : date k 0 true=2^k := by simp [date]
  have z := control h d 0 true (by rw [eq];omega)
  rwa [eq,Bool.and_true] at z

end Field.Crystal.Dial

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
