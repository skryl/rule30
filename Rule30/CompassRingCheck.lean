import Rule30.CompassRingSeek

/-!
All later searches and comparisons in one command fit within the
proposed budget. The fresh branch uses the successor of the known
pop address. The search branch supplies its own final address.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Ring
open HeadPilot (q)
open Pulse (Word)
open Queue (someUpTo anyBound someBit anyBit)

def writeAt (j : Nat) (x : Row) (d : Option Counts) (t : Nat) :=
  match d with
  | none => decide (t=0)
  | some c =>
    (x 2 && q.marksAt (4*j) c.fresh x t) ||
    someUpTo t fun k => someBit fun b => someUpTo t fun a =>
      seek (a+1) x k b a && someUpTo (t-a) fun e =>
        let y := q.after x a
        q.marksAt (4*k) (c.last b) y e &&
          q.firstAt (q.after y e) (fun z => q.matchesAt z x (4*k)) (t-a-e)

theorem writeCheck (j : Nat) (w : Word) (d : Option Counts) (t : Nat) :
    writeAt j (row j w) d t=true ↔ Write (row j w) d t := by
  cases d with
  | none =>
    rw [writeAt,decide_eq_true_eq]
    constructor
    · rintro rfl;exact .idle
    intro e;cases e;rfl
  | some c =>
    simp only [writeAt,Bool.or_eq_true,Bool.and_eq_true,anyBound,anyBit,q.counted,q.probe,
      seekCheck (Nat.lt_succ_self _)]
    constructor
    · rintro (⟨z,g⟩|⟨k,_,b,a,ha,g,e,he,u,v⟩)
      · exact .fresh z (touch ..) g
      have r := Write.last (c:=c) (r:=t-a-e) g u v
      rwa [show a+e+(t-a-e)=t by omega] at r
    intro r
    cases r with
    | fresh z p a =>
      have f := q.unique p (touch j w)
      rw [f] at a
      exact .inl ⟨z,a⟩
    | @last _ k b a e r g u v =>
      have := searchBound g
      exact .inr ⟨k,by omega,b,a,by omega,g,e,by omega,u,
        by rw [show a+e+r-a-e=r by omega];exact v⟩

def eventAt (d : Bank) (x : Row) (t : Nat) :=
  someUpTo t fun j => someUpTo t fun a => popAt x j a &&
    writeAt (j+1) (q.after x a) (choose d x) (t-a)

theorem eventCheck (j : Nat) (w : Word) (d : Bank) (t : Nat) :
    eventAt d (row j w) t=true ↔ Event d (row j w) t := by
  simp only [eventAt,anyBound,Bool.and_eq_true,popCheck]
  constructor
  · rintro ⟨i,_,a,ha,g,v⟩
    obtain ⟨rfl,_,_,z⟩ := bounded g
    rw [z,writeCheck] at v
    rw [←z] at v
    exact ⟨_,_,_,g,v,by omega⟩
  rintro ⟨i,a,e,g,v,rfl⟩
  obtain ⟨rfl,f,_,z⟩ := bounded g
  refine ⟨_,by omega,a,by omega,g,?_⟩
  rw [z,writeCheck,Nat.add_sub_cancel_left,←z]
  exact v

end Rule30.Rotor.Front.Pair.Compass.Ring
