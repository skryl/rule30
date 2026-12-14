import Rule30.WatchRayPair

/-!
For every k, two store visits agree through k cells and the same
period-155 reader still separates them by a stationary alarm.
Its scan must travel far enough for information beyond k to arrive.
-/
namespace Rule30.Watched.Control.Motion.Vault.Ray

open FeedRail
open Diagonal.Packets.Ground renaming right → ray

theorem walked {x y k : Nat} (h : x%2^k=y%2^k) (n j : Nat) (e : j+2*n<k) :
    (walk x n).testBit j=(walk y n).testBit j := by
  induction n generalizing j with
  | zero =>
    rw [walk,walk]
    exact (Match.same h j (by omega)).trans (Rule30.Watched.initial _ _ _ (by omega)).symm
  | succ n ih =>
    rw [walk,walk,hop_bit,hop_bit,ih _ (by omega),ih _ (by omega),ih _ (by omega)]

theorem far {x y k n : Nat} {b : Bool} (h : x%2^k=y%2^k) (e : Split x y n b) :
    k≤2*n+1 := by
  by_cases l : k≤2*n+1
  · exact l
  apply False.elim
  apply e.2
  rw [entry,entry,input,input,letter,letter,walked h n 0 (by omega),walked h n 1 (by omega)]

theorem same_through {x y k : Nat} {r : Probe} (h : x%2^k=y%2^k) (e : r.patch x=r.patch y) :
    ∀ i≤(↑r.startAt:Int)+↑k,r.initialAt x i=r.initialAt y i := by
  intro i hi
  rw [Probe.initialAt,Probe.initialAt,shift,shift,e,build,build]
  split
  · rfl
  exact (Match.same h _ (by omega)).trans (Rule30.Watched.initial _ _ _ (by omega)).symm

def paired (d i j n : Nat) (b : Bool) :=
  reader n b (max (time (pre d i)) (time (pre d j)))

theorem two_visits {s : Slot} {x : Nat} (h : s.pattern.has x) (d i j : Nat) (lt : i<j) :
    ∃ n<bound d (j-i), ∃ b,Compare d i j x (paired d i j n b) := by
  obtain ⟨n,a,b,e⟩ := separate h d i (j-i) ⟨0,by omega⟩ ⟨j-i,by omega⟩
    (by intro f;have := congrArg Fin.val f;dsimp only at this;omega)
  dsimp only at e
  rw [Nat.add_zero,show i+(j-i)=j by omega] at e
  exact ⟨n,a,b,compare h e⟩

theorem arbitrarily_far {s : Slot} {x : Nat} (h : s.pattern.has x) (d start k : Nat) :
    ∃ i j, i<j ∧ j≤2^k ∧
    ∃ n<bound d (2^k), ∃ b,
      let r := paired d (start+i) (start+j) n b
      let u := data [invert d] x (start+i)
      let v := data [invert d] x (start+j)
      k≤2*n+1 ∧ u%2^k=v%2^k ∧
      (∀ l≤(↑r.startAt:Int)+↑k,r.initialAt u l=r.initialAt v l) ∧
      Compare d (start+i) (start+j) x r := by
  obtain ⟨i,j,l,g,a,n,t,b,e⟩ := deep h d start k
  have c := compare h e
  exact ⟨i,j,l,g,n,t,b,far a e,a,same_through a c.1,c⟩

end Rule30.Watched.Control.Motion.Vault.Ray
