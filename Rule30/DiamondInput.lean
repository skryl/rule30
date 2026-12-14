import Rule30.DiamondBounds

/-!
At entry the controller is a single bit at j+73. The lower and
upper storage rays begin at j−89 and j−1. Either data bit and the
controller can be reprogrammed at their literal cells. All future
unread instructions stay intact.
-/
namespace Rule30.Diamond
open Packet Plan.Packed Stride Cert
open Forward (put)
open Forward.Cert (edit edited)

variable {r : Row} {j : Int} {c : Bool} {p : Program}

theorem read (h : Ready r j c p) : r (j+73)=c := by
  have u := h.reg 73 (by decide)
  change (state c).testBit 73 = r (j+↑(73:Nat)) at u
  exact u.symm.trans (ports c (p 0)).1

theorem inputs (h : Ready r j c p) (k : Nat) :
    r (j-436*k-89)=(p k).1 ∧ r (j-436*k-1)=(p k).2 := by
  obtain ⟨_,a,b⟩ := ports c (p k)
  have eq : Has r (j-436*(↑k+1)) 436 (packet (p k)) := h.tape k
  rw [eq _ (by decide),show j-436*(↑k+1)+↑(347:Nat)=j-436*k-89 by omega] at a
  rw [eq _ (by decide),show j-436*(↑k+1)+↑(435:Nat)=j-436*k-1 by omega] at b
  exact ⟨a,b⟩

theorem replace (h : Ready r j c p) (b : Bool) :
    Ready (put r (j+73) b) j b p := by
  constructor
  · have a : Has r j 76 (state c) := h.reg
    have e := edited a 73 b
    exact e.replace (Nat.le_refl _) (show agree 76 (edit (state c) 73 b)
      (state b)=true by cases c <;> cases b <;> decide)
  intro k i hi
  rw [h.tape k i hi,put,if_neg]
  change i<436 at hi
  change j-436*(↑k+1)+↑i≠j+73
  omega

theorem next (h : Ready r j c p) :
    Ready (run r 288) (j-148) (act (p 0) c) (fun i => p (i+1)) := by
  have e := h.next valid
  rw [show j+↑reader.ticks-↑reader.width=j-148 by
    change j+(288:Int)-436=j-148;omega] at e
  exact e

theorem window (h : Ready r j c p) :
    Has r (j-872) 948 (block (p 1) (p 0) c) := by
  have a : Has r (j-436) 436 (packet (p 0)) := h.tape 0
  have b : Has r (j-872) 436 (packet (p 1)) := h.tape 1
  have d : Has r j 76 (state c) := h.reg
  have e := a.append (m:=76) (b:=state c)
    (by rw [show j-436+↑(436:Nat)=j by omega]; exact d)
  exact b.append (m:=512) (b:=join 1 436 (packet (p 0)) (state c))
    (by rw [show j-872+↑(436:Nat)=j-436 by omega]; exact e)

theorem old (h : Ready r j c p) :
    run r 47 (j-42)=(!(p 0).1) ∧ run r 47 (j+46)=(!(p 0).2) ∧
    run r 47 (j+47)=c ∧ run r 47 (j+48)=false := by
  obtain ⟨check,a,b,d,e⟩ := prior (p 1) (p 0) c
  have g := sound (window h) check
  rw [times.1] at g
  rw [g _ (by decide),show j-872+↑(47:Nat)+↑(783:Nat)=j-42 by omega] at a
  rw [g _ (by decide),show j-872+↑(47:Nat)+↑(871:Nat)=j+46 by omega] at b
  rw [g _ (by decide),show j-872+↑(47:Nat)+↑(872:Nat)=j+47 by omega] at d
  rw [g _ (by decide),show j-872+↑(47:Nat)+↑(873:Nat)=j+48 by omega] at e
  exact ⟨a,b,d,e⟩

theorem screen (h : Ready r j c p) :
    Has (run r 48) (j-824) (n48 c) (snap (p 1) (p 0) c) := by
  have a := sound (window h) (first _ _ _).1
  rwa [times.2.1,show j-872+↑(48:Nat)=j-824 by omega] at a

theorem written (h : Ready r j c p) :
    run r 48 (j-41)=(p 0).1 ∧ run r 48 (j+47)=updated c (p 0).2 := by
  obtain ⟨_,a,b⟩ := first (p 1) (p 0) c
  rw [screen h _ (by cases c <;> decide),show j-824+↑(783:Nat)=j-41 by omega] at a
  rw [screen h _ (by cases c <;> decide),show j-824+↑(871:Nat)=j+47 by omega] at b
  exact ⟨a,b⟩

end Rule30.Diamond
