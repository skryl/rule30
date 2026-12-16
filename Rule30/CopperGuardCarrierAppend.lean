import Rule30.CopperGuardCarrierTape

/-!
Cost of adding the first generated Guard delimiter to a transported
survivor. The source transition and carrier rows are proved separately.
No Rule 30 writer between them is assumed or supplied.
-/
namespace Rule30.Rotor.Front.Pair.Compass.CopperGuard.Carrier
open Pulse (Word)
open Plan (Target)
open Siren (Cell Tape plain after)

theorem more (u : Tape) :
    bank (u++[none])=store (bank u) (2*↑u.length) true := by
  funext i
  rw [store,bank,bank]
  by_cases a : i<0
  · rw [if_pos a,if_pos a,if_neg (by omega)]
  rw [if_neg a,if_neg a]
  by_cases b : i.toNat/2<u.length
  · rw [if_neg (by omega),List.getElem?_append_left b]
  by_cases k : i.toNat/2=u.length
  · rw [List.getElem?_append_right (by omega),k,Nat.sub_self,
      List.getElem?_eq_none (by omega : u.length≤u.length)]
    by_cases d : i=2*↑u.length
    · rw [if_pos d,show i.toNat%2=0 by omega];rfl
    rw [if_neg d,show i.toNat%2=1 by omega];rfl
  rw [List.getElem?_eq_none (by simp;omega),List.getElem?_eq_none (by omega),if_neg (by omega)]

theorem oneSite (u : Tape) (t : Nat) (h : t%12=0) (i : Int) :
    run (load (u++[none])) t i=
      if i=↑t-96*(u.length:Int) then true else run (load u) t i := by
  rw [load,more,cell _ _ _ _ _ h,show (48:Int)*(2*↑u.length)=96*↑u.length by omega]
  rfl

theorem oldPin (u : Tape) (t : Nat) (h : t%12=0) :
    run (load u) t (↑t-96*(u.length:Int))=false := by
  have e := flagCell (bank u) ↑(2*u.length) t h
  rw [show 48*(↑(2*u.length):Int)=96*↑u.length by omega,even,
    List.getElem?_eq_none (by omega)] at e
  exact e

theorem unmarked (w : Word) (t : Nat) : listen (load (plain w)) t≠true := by
  intro g
  obtain ⟨n,_,e⟩ := (marked _ t).mp g
  have l : none∈plain w := List.mem_of_getElem? e
  simp [plain] at l

theorem delimiter (w : Word) (t : Nat) :
    listen (load (plain w++[none])) t=true ↔ t=96*w.length+9 := by
  rw [marked]
  have f : (plain w).length=w.length := by simp [plain]
  constructor
  · rintro ⟨n,e,g⟩
    by_cases l : n<(plain w).length
    · rw [List.getElem?_append_left l] at g
      have := List.mem_of_getElem? g
      simp [plain] at this
    by_cases a : n=(plain w).length
    · omega
    rw [List.getElem?_eq_none (by simp;omega)] at g
    contradiction
  intro h
  refine ⟨(plain w).length,by omega,?_⟩
  rw [List.getElem?_append_right (by omega),Nat.sub_self]
  rfl

theorem cost (p : Target) (j : Nat) (b : Bool) (w : Word)
    (g : p.marked (Seal.state p j (b::w))) :
    after (packet p j (some b::plain w)) 4=packet p (j+1) (plain w++[none]) ∧
    (∀ t, listen (load (plain w++[none])) t=true ↔ t=96*w.length+9) ∧
    (∀ t, t%12=0 → ∀ i, run (load (plain w++[none])) t i=
      if i=↑t-96*(w.length:Int) then true else run (load (plain w)) t i) := by
  refine ⟨?_,delimiter w,?_⟩
  · rw [cycle,Siren.write,Siren.signal g]
  intro t h i
  simpa [plain] using oneSite (plain w) t h i

end Rule30.Rotor.Front.Pair.Compass.CopperGuard.Carrier
