import Rule30.MovingReelNineSend

/-!
The first 30 western cells include the eight-cell terminal. The
remaining 44 ticks restore the phase and make no further report.
-/
namespace Rule30.MovingReel.Nine
open Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback (wall)
open Rotor.Front.Pair.Compass.Queue.Flare (lit)
open Sieve (site Tip)
open Horn (Live Open)

variable {z y : Row} {i t k : Nat} {j : Int}

theorem bits (a : Tip y) (l : i+t<88) : cell y i t=cell wall i t := by
  induction i using Nat.strongRecOn generalizing t with
  | ind i ih =>
    by_cases h : t<66
    · cases i with
      | zero => rw [cell,cell,if_pos h,if_pos h,pair,pair]
      | succ i =>
        rw [past i h,past i h,ih i (by omega) (by omega),ih i (by omega) (t:=t+1) (by omega)]
        cases i with
        | zero => rw [pair,pair]
        | succ i =>
          have d := ih i (by omega) (t:=t) (by omega)
          rw [cell,cell,if_pos h,if_pos h] at d
          rw [pair,pair]
          dsimp only
          rw [d]
    rw [cell,cell,if_neg h,if_neg h]
    exact a _ (by unfold site;omega) (by unfold site;omega)

private theorem top (i : Fin 30) : cell wall i.val 0=pulse (site i.val) := by
  decide +revert +kernel

theorem header (a : Open y) (l : -24≤j) : send y j=pulse j := by
  rw [send]
  split
  · have q := top ⟨(5-j).toNat,by omega⟩
    dsimp only at q
    rw [bits a.1 (by omega),q,show site (5-j).toNat=j by unfold site;omega]
  exact ((ready false).2 _ (by omega)).symm

theorem install (a : Open y) : Open (send y) := by
  refine ⟨?_,fun _ l=>by rw [send,if_neg (by omega)]⟩
  intro j l h
  rw [header a (by omega),pulse,if_neg (by omega)]

theorem joint (f : Live z (send y)) (a : Open y) :
    ∃x,Live x pulse ∧ ∀j≥(-24:Int),z j=x j := by
  rcases f with e|e
  · rw [e]
    exact ⟨pulse,.inl rfl,fun _ l=>header a l⟩
  let x : Row := fun j=>if j<6 then pulse j else z j
  refine ⟨x,.inr ⟨fun _ h=>if_pos h,?_⟩,?_⟩
  · rw [Gauge.Shield,
      Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Stamp,
      Center.words_equal (y:=z) (b:=6) (fun i _=>by rw [show x (6+↑i)=z (6+↑i) from
        if_neg (by omega)])]
    exact e.2
  intro j l
  unfold x
  split
  · rw [e.1 _ (by omega),header a l]
  rfl

theorem pin (f : Live z (send y)) (a : Open y) (l : t<3) : run z t (-17)=true := by
  obtain ⟨x,g,q⟩ := joint f a
  have r : run z t (-17)=run x t (-17) := light_cone (fun _ h _=>q _ (by omega))
  exact r.trans (triple g l)

theorem cutPin (f : Live z (send y)) (a : Open y) (l : t<3) (h : t+k≤22) :
    ¬lit (run (edit z t) k) := by
  obtain ⟨x,g,q⟩ := joint f a
  have w (j : Int) (d : -2≤j) : run (edit z t) k j=run (edit x t) k j := by
    apply light_cone
    intro i m _
    have r (u : Int) (e : -24+↑t≤u) : run z t u=run x t u :=
      light_cone (fun _ h _=>q _ (by omega))
    rw [edit,edit,Sieve.flip,Sieve.flip,Rotor.Front.Pair.Compass.Growth.replace,
      Rotor.Front.Pair.Compass.Growth.replace,r _ (by omega),r _ (by omega)]
  rw [lit,w _ (by decide),w _ (by decide),w _ (by decide),w _ (by decide)]
  exact sensitive g l h

private theorem times (t : Fin 66) :
    (cell wall 7 t.val=false ∧ cell wall 6 t.val=false ∧
      cell wall 5 t.val=true ∧ cell wall 4 t.val=true) ↔ t.val=22 := by
  decide +revert +kernel

theorem once (f : Live z (send y)) (a : Open y) (l : t<66) :
    lit (run z t) ↔ t=22 := by
  have q := (along f (Nat.le_of_lt l)).left
  rw [lit,←show site 7=(-2) by decide,←show site 6=(-1) by decide,
    ←show site 5=0 by decide,←show site 4=1 by decide,q,q,q,q,
    bits a.1 (by omega),bits a.1 (by omega),bits a.1 (by omega),bits a.1 (by omega)]
  exact times ⟨t,l⟩

end Rule30.MovingReel.Nine
