import Rule30.PentaHeddleRead

/-! One raw edit on a writing visit reaches the subsequent generated
pop and reverses the same local clock. The channel has one independent
phase, so later unrelated contacts are also changed. -/
namespace Rule30.Penta.Heddle
open Rotor.Front.Pair.Compass.Queue.Flare
open DoubleRelay.Bobbin.Track
set_option Elab.async false

def changed (b : Bool) (n t u : Nat) :=
  run (Quiet.Beam.veto (row b n) t (position n t)) (u-t) (position n u)

theorem crosses (b : Bool) (n t u : Nat) (a : t≤u) (l : u≤span n) :
    changed b n t u=(!ray b n u) := by
  have x := Pin.Passage.carries (opened b n t) (show u-t≤span n-t by omega)
  rw [Nat.add_sub_of_le a,show position n t-↑(u-t)=position n u by unfold position;omega] at x
  rw [changed,←Pin.Passage.splice,←run_add,Nat.add_sub_of_le a]
  exact x

theorem editWrite (b : Bool) (n i j : Nat) (l : i<n) (h : j<2) :
    let t := atMask (sender b i) j
    let m := nextSlot n i j
    changed b n t (atHead n m)=(!pop b n m) ∧
      ((∃v,Pin.Passage.pair (change b n t) v) ↔ ¬halts b n) := by
  have e := (returnBit b n j i l h).2.2.2.2.1
  have a := legal n (nextSlot n i j) (by unfold nextSlot;omega)
  exact ⟨crosses b n _ _ (Nat.le_of_lt e) a,reverses b n _ (by omega) (by omega)⟩

theorem editHead (b : Bool) (n k : Nat) (l : k<4*n) :
    (∃v,Pin.Passage.pair (change b n (atHead n k)) v) ↔ ¬halts b n :=
  reverses b n _ (by omega) (legal _ _ l)

theorem lastHead (b : Bool) (n : Nat) (l : 0<n) :
    (tape b n (4*n-1)).head?=some (!b) ∧
    pop b n (4*n-1)=(!b) ∧ atHead n (4*n-1)=24*n-5 := by
  have d : 4*n-1<4*n := by omega
  rw [heads b n _ d,literal b n _ d,head,if_neg (by omega),
    atHead,phase,decide_eq_true (by omega : ¬(4*n-1<2*n ∧ (4*n-1)%2=0))]
  simp;omega

theorem signal (b : Bool) (n : Nat) (l : 0<n) :
    ((∃v,Pin.Passage.pair (movie b n) v) ↔ halts b n) ∧
    (∀k<4*n, (tape b n k).head?=some (pop b n k) ∧
      ((∃v,Pin.Passage.pair (change b n (atHead n k)) v) ↔ ¬halts b n)) ∧
    (∀i<n,∀j<2,
      changed b n (atMask (sender b i) j) (atHead n (nextSlot n i j))=
        (!pop b n (nextSlot n i j)) ∧
      ((∃v,Pin.Passage.pair (change b n (atMask (sender b i) j)) v) ↔ ¬halts b n)) :=
  ⟨detects b n l,fun k a => ⟨heads _ _ k a,editHead _ _ k a⟩,fun i a j e => editWrite _ _ i j a e⟩

end Rule30.Penta.Heddle
