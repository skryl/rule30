import Rule30.CompassBellApertureSevenSoundPortRivetLoopRise

/-! A single changed initial cell switches a never-marking
growing input to one marking after arbitrarily many genuine
11 comparisons. The restricted source prediction is nonregular. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Loop
open Bell.Crest.Scan

def pair (m n : Nat) := Rise.pair (ones m) (ones n)

theorem fits {m n : Nat} (h : n≤m) : Domain (pair m n) m := by
  rw [Domain,pair,(Rise.counts _ _).1,(Rise.counts _ _).2]
  have l := Nat.two_pow_pos n
  have v := Nat.pow_le_pow_right (by decide : 0<2) h
  unfold ones
  omega

theorem fixed (m : Nat) : tape (pair m m)=base :=
  equal (fits (Nat.le_refl m)) ((Rise.counts _ _).1.trans (Rise.counts _ _).2.symm)

theorem activeAt (d : Nat) : tape (pair (d+1) d)=change d := by
  rw [installed]
  apply onlyOne
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [sends (fits (Nat.le_succ d)),decide_eq_true_eq]
  change (Rise.operands (family d true false) i).1≠
    (Rise.operands (family d true false) i).2 ↔ _
  rw [Rivet.operands]
  change decide (i<d+1) ≠ decide (i<d) ↔ i=d
  rw [ne_eq,Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
  omega

theorem firstPass (d : Nat) : Rise.FirstPass (pair (d+1) d) d :=
  (bothOrders d (by decide : true≠false)).1

theorem different (d : Nat) :
    let x := tape (pair (d+1) d)
    let y := tape (pair (d+1) (d+1))
    (∀i,i≠pin d → x i=y i) ∧ x (pin d)= !y (pin d) ∧
    Loss x (date d) ∧ ¬alarm.eventually y ∧
    Chain.First Rise.target (CTS.initial Rise.target.prog (Rise.seed (pair (d+1) d)))
      (Rise.command (pair (d+1) d) d) := by
  rw [activeAt,fixed]
  exact ⟨(single d).2,(single d).1,(late d).1,fun ⟨_,g⟩=>noAlarm admitted _ g,
    Rise.firstCommand (firstPass d)⟩

theorem strict {m n : Nat} (h : n≤m) :
    alarm.eventually (tape (pair m n)) ↔ m≠n := by
  rw [verdict (fits h),Rise.reaches,Rise.classification,pair,
    (Rise.counts _ _).1,(Rise.counts _ _).2]
  constructor
  · exact fun v e=>v (by rw [e])
  intro v e
  have a : 2^m=2^n := by
    have u := Nat.two_pow_pos m
    have l := Nat.two_pow_pos n
    unfold ones at e
    omega
  have b := congrArg Nat.log2 a
  rw [Nat.log2_two_pow,Nat.log2_two_pow] at b
  exact v b

theorem hard :
    ¬Ring.Peak.Color.regular (fun w=>alarm.eventually (walk.row w)) := by
  rintro ⟨S,⟨count⟩,init,read,flag,ok⟩
  let front (m : Nat) := Rise.body (List.replicate (ones m) true)
  let rear (n : Nat) := Rise.seed (List.replicate (ones n) false)
  let state (m : Nat) := (front m).foldl read init
  have split (m n : Nat) : Rise.seed (pair m n)=front m++rear n := by
    simp only [front,rear,Rise.seed,pair,Rise.pair,Rise.body,List.flatMap_append,List.append_assoc]
  have test (m n : Nat) (l : n≤m) : flag ((rear n).foldl read (state m))=true ↔ m≠n := by
    rw [show (rear n).foldl read (state m)=(Rise.seed (pair m n)).foldl read init
      by rw [split,List.foldl_append],ok]
    exact strict l
  have sep (m n : Nat) (l : n<m) (e : state m=state n) : False := by
    have v := (test m n (by omega)).mpr (by omega)
    rw [e] at v
    exact (test n n (by omega)).mp v rfl
  suffices count.size+1≤count.size by omega
  apply Triad.numbers (fun i=>count.index (state i)) _ _ (fun i _=>count.below _)
  intro i j _ _ eq
  have a := count.distinct _ _ eq
  by_cases l : i<j
  · exact False.elim (sep j i l a.symm)
  by_cases g : j<i
  · exact False.elim (sep i j g a)
  omega

end Loop

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
