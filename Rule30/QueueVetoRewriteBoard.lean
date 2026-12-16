import Rule30.QueueVetoRewriteBase

/-! Rewind each of two targets differing at exactly the raw
generated head. Both keep one and the same upper carrier. -/
namespace Rule30.QueueVeto.Rewrite
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body)

variable (n : Nat) (b : Bool)

def plate : Row := fun i =>
  if i≤31 then Coupler.install 0 b i else run (guide n) (delay n) i

def start := Edge.rewind (plate n b) (↑(delay n)) (date n)
def west : Int := 0-41*↑(date n)

theorem panel : Coupler.Panel (plate n b) 0 :=
  (Coupler.panel 0 b).free (fun i l => by rw [plate,if_pos (by omega)])

theorem polarity : plate n b 31=b := by
  rw [plate,if_pos (by decide)]
  exact Coupler.contact 0 b

theorem samePlate (i : Int) (l : i≠31) : plate n false i=plate n true i := by
  by_cases g : i>31
  · rw [plate,plate,if_neg (by omega),if_neg (by omega)]
  by_cases h : i≤0
  · obtain ⟨j,rfl⟩ : ∃ j : Nat,i=0-↑j := ⟨(-i).toNat,by omega⟩
    rw [(panel n false).1,(panel n true).1]
  obtain ⟨j,rfl⟩ : ∃ j : Nat,i=0+1+↑j := ⟨(i-1).toNat,by omega⟩
  rw [←(panel n false).2 j (by omega),←(panel n true).2 j (by omega)]

theorem stopped (i : Int) (l : ↑(delay n)<i) : plate n b i=false := by
  rw [plate,if_neg (by unfold delay at l;omega)]
  have a : ∀ t : Nat, ∀ j : Int, ↑t<j → run (guide n) t j=false := by
    intro t
    induction t with
    | zero => simpa only [run,Int.natCast_zero] using guideBlank n
    | succ t ih =>
      intro j hj
      rw [run,step,ih _ (by omega),ih _ (by omega),ih _ (by omega)]
      rfl
  exact a _ _ l


theorem restored : run (start n b) (date n)=plate n b :=
  (Edge.restored (stopped n b) _).1

private theorem zero {x : Row} {h : Int} (a : ∀ i>h,x i=false)
    (n : Nat) (i : Int) (l : h-↑n<i) : Edge.rewind x h n i=false :=
  (Edge.restored a n).2 0 (Nat.zero_le _) i (by omega)

theorem support (i : Int) (l : roof n+2<i) : start n b i=false :=
  zero (stopped n b) (date n) i (by have := summit n;omega)

theorem finite : Edge.Finite (start n b) := ⟨_,support n b⟩

theorem left : Lower (start n b) (west n) 4 :=
  Copper.rewound (d:=0) (T:=date n) (by rw [restored];exact (panel n b).1)

theorem atEntry (i : Int) (l : ref.tap (rank n)<i) :
    run (start n b) (entry n) i=guide n i := by
  have e : ∀ j≥i, frame (run (start n b) (entry n)) (delay n) j=frame (guide n) (delay n) j := by
    intro j hj
    rw [frame,←run_add,sum,restored,plate,if_neg,frame]
    have := sum n
    rw [position,ray] at l
    omega
  exact Edge.previous ((finite n b).run _) ⟨0,guideBlank n⟩ e i (by omega)

theorem header : Top (start n b) (roof n) 5 := by
  apply Edge.recoverTop (t:=entry n) (finite n b)
  intro i
  rw [frame,atEntry n b _ (by
      have := strict n
      rw [position]
      omega),show roof n+↑i+↑(entry n) = -2+↑i by unfold roof;omega]
  exact guideTop n i

end Rule30.QueueVeto.Rewrite
