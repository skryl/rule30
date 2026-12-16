import Rule30.WatchHeadCanalTwinGateFlow

/-! Each tape read uses fixed sites, occupancy flags and raw payloads.
After the first eight reads, the same schedule repeats every 13 ticks. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinGate
open Packet
open Meter.Thirteen
open Two (Data)
set_option Elab.async false
variable {x y : Row} {p : Data} {a : Bool} {k t : Nat}

theorem same (h : ∀i : Int, -3≤i → i≤↑(top k) → x i=y i) : view x k=view y k := by
  by_cases e : k<8
  · have u : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 := by omega
    rcases u with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · simp only [view,show 0<8 by decide,↓reduceIte,boot]
      rw [h 26 (by decide) (by decide),
          h 24 (by decide) (by decide),
          h 22 (by decide) (by decide),
          h 21 (by decide) (by decide)]
    · simp only [view,show 1<8 by decide,↓reduceIte,boot]
      rw [h 22 (by decide) (by decide),
          h 21 (by decide) (by decide),
          h 24 (by decide) (by decide),
          h 25 (by decide) (by decide),
          h 18 (by decide) (by decide)]
    · simp only [view,show 2<8 by decide,↓reduceIte,boot]
      rw [h 20 (by decide) (by decide),
          h 17 (by decide) (by decide),
          h 23 (by decide) (by decide),
          h 16 (by decide) (by decide),
          h 18 (by decide) (by decide)]
    · simp only [view,show 3<8 by decide,↓reduceIte,boot]
      rw [h 21 (by decide) (by decide),
          h 22 (by decide) (by decide),
          h 19 (by decide) (by decide),
          h 18 (by decide) (by decide),
          h 20 (by decide) (by decide),
          h 16 (by decide) (by decide),
          h 17 (by decide) (by decide)]
    · simp only [view,show 4<8 by decide,↓reduceIte,boot]
      rw [h 20 (by decide) (by decide),
          h 16 (by decide) (by decide),
          h 13 (by decide) (by decide),
          h 18 (by decide) (by decide),
          h 15 (by decide) (by decide),
          h 14 (by decide) (by decide)]
    · simp only [view,show 5<8 by decide,↓reduceIte,boot]
      rw [h 16 (by decide) (by decide),
          h 20 (by decide) (by decide),
          h 15 (by decide) (by decide)]
    · simp only [view,show 6<8 by decide,↓reduceIte,boot]
      rw [h 13 (by decide) (by decide),
          h 12 (by decide) (by decide),
          h 11 (by decide) (by decide),
          h 17 (by decide) (by decide),
          h 10 (by decide) (by decide)]
    · simp only [view,show 7<8 by decide,↓reduceIte,boot]
      rw [h 6 (by decide) (by decide),
          h 10 (by decide) (by decide),
          h 7 (by decide) (by decide),
          h 9 (by decide) (by decide)]
  have l : top k=6 := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt e)
    rw [Nat.add_comm];rfl
  rw [l] at h
  unfold view
  rw [if_neg e,if_neg e]
  simp only [head,middle,last,h (-3) (by decide) (by decide),h 6 (by decide) (by decide),
    h 1 (by decide) (by decide),h 3 (by decide) (by decide),h 5 (by decide) (by decide),
    h 4 (by decide) (by decide),h 2 (by decide) (by decide),h (-2) (by decide) (by decide)]

theorem Start.finite (h : Start x p) (l : k<count p) :
    view (run x (time k)) k=(Split.current p k).tape := by
  obtain ⟨e,w,g⟩ := displayCheck p ⟨k,l⟩
  dsimp only at e w g
  obtain ⟨_,v,r,u⟩ := h.path e
  refine (same ?_).trans (g v r)
  intro i f b
  have z := u (i+40).toNat (by omega)
  rw [show (-41:Int)+1+↑(i+40).toNat=i by omega] at z
  exact z.symm

theorem lockedHead (h : Locked x 0 t) (e : t%13=6) : head x=Cycle.solo := by
  have g : x (-3)=false := (h.1.phase (u:=6) e) 3
  obtain ⟨_,z,r,u⟩ := h
  rw [e] at r
  have f : ∀q∈Canal.safe 6, q.testBit 5=true ∧ q.testBit 2=true ∧ q.testBit 4=false :=
    by decide +kernel
  obtain ⟨a,b,c⟩ := f z r
  have d : x 6=true := (u 5 (by decide)).symm.trans a
  have s : x 3=true := (u 2 (by decide)).symm.trans b
  have l : x 5=false := (u 4 (by decide)).symm.trans c
  rw [head,g,d,s,l]; rfl

theorem lockedMiddle (h : Locked x 0 t) (e : t%13=11) : middle x=Cycle.pair := by
  obtain ⟨_,z,r,u⟩ := h
  rw [e] at r
  have f : ∀q∈Canal.safe 11, q.testBit 0=false ∧ q.testBit 3=false ∧ q.testBit 1=true :=
    by decide +kernel
  obtain ⟨a,b,c⟩ := f z r
  have d : x 1=false := (u 0 (by decide)).symm.trans a
  have s : x 4=false := (u 3 (by decide)).symm.trans b
  have l : x 2=true := (u 1 (by decide)).symm.trans c
  rw [middle,d,s,l]; rfl

theorem lockedLast (h : Locked x 0 t) (e : t%13=5) : last x=Cycle.solo := by
  have g : x (-2)=true := (h.1.phase (u:=5) e) 2
  obtain ⟨_,z,r,u⟩ := h
  rw [e] at r
  have f : ∀q∈Canal.safe 5, q.testBit 2=false := by decide +kernel
  have s : x 3=false := (u 2 (by decide)).symm.trans (f z r)
  rw [last,g,s]; rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinGate
